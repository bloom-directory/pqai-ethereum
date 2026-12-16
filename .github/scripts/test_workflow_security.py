"""Keep privileged claim reconciliation separate from contributor code."""
import json
from pathlib import Path
import subprocess
import unittest


WORKFLOWS = Path(__file__).resolve().parents[1] / "workflows"


def workflow(name):
    # Use the runner's standard Ruby YAML parser without installing packages.
    result = subprocess.check_output([
        "ruby", "-ryaml", "-rjson", "-e",
        "puts JSON.generate(YAML.safe_load(STDIN.read))",
    ], input=(WORKFLOWS / name).read_bytes())
    return json.loads(result)


class WorkflowSecurityTests(unittest.TestCase):
    def test_leases_only_runs_trusted_main(self):
        leases = workflow("leases.yml")
        # YAML 1.1 parsers interpret an unquoted 'on' as true.
        events = leases.get("on", leases.get("true"))
        self.assertEqual(events["pull_request_target"]["branches"], ["main"])
        self.assertEqual(leases["permissions"], {
            "contents": "read", "checks": "read", "actions": "read",
            "issues": "write", "pull-requests": "write",
        })
        self.assertEqual(set(leases["jobs"]), {"reconcile"})
        job = leases["jobs"]["reconcile"]
        for config in (leases, job):
            self.assertNotIn("env", config)
            self.assertNotIn("defaults", config)
        self.assertNotIn("permissions", job)
        self.assertNotIn("container", job)
        self.assertNotIn("services", job)
        checkout, reconcile = job["steps"]
        self.assertRegex(checkout["uses"], r"^actions/checkout@[0-9a-f]{40}$")
        self.assertEqual(checkout, {
            "uses": checkout["uses"],
            "with": {"ref": "refs/heads/main", "persist-credentials": False},
        })
        reconcile.pop("name", None)
        self.assertEqual(reconcile, {
            "env": {"GH_TOKEN": "${{ secrets.GITHUB_TOKEN }}",
                    "GH_REPO": "${{ github.repository }}"},
            "run": "python3 -B .github/scripts/leases.py",
        })

    def test_contributor_replay_is_read_only(self):
        replay = workflow("recheck.yml")
        self.assertEqual(replay["permissions"], {"contents": "read"})
        self.assertNotIn("permissions", replay["jobs"]["replay"])
        for name, job in replay["jobs"].items():
            if "permissions" in job:
                guard = "github.ref == 'refs/heads/main'"
                if name == "publish-workspace":
                    guard += " && needs.replay.outputs.workspace == 'success'"
                self.assertEqual(job["if"], guard)
        events = replay.get("on", replay.get("true"))
        self.assertIn("pull_request", events)
        self.assertNotIn("pull_request_target", events)
