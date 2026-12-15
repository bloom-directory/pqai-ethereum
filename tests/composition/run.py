"""Replay a synthetic two-module lifecycle in a temporary registry."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / ".github/scripts"))
import accept


def register(tree, name, config, entries):
    folder = tree / "targets" / name
    folder.mkdir(parents=True)
    (folder / "verify.conf").write_text(config)
    (folder / "milestones.json").write_text(json.dumps({"milestones": entries}))
    return folder


def replay(tree, name, expected):
    config = accept.load_config(tree)
    report = accept.check_target(config, name, tree, tree, None, False,
                                 accept.load_allowlist(ROOT), capture_wasm=True)
    assert report["proved"] == expected, report
    report["checked_wasm"] = accept.bundle_target(config["targets"][name], report)
    print(name, report["proved"], list(report["checked_wasm"]), flush=True)
    return report


def run(tree):
    shutil.copytree(ROOT / ".github", tree / ".github")
    shutil.copy(ROOT / "verify", tree)
    shutil.copytree(ROOT / "proof", tree / "proof")
    shutil.copy(HERE / "Constant.v", tree / "proof")
    provider = register(tree, "provider", """proof Provider
statement Specs.ProviderSpec.accepted
source proof
source targets/provider
contract LinkSpec targets/provider/Contract.v
contract ProviderSpec ProviderSpec.v
artifact provider_bytes targets/provider/provider.wat
""", [dict(id="provider.value", statement="provide", theorem="value_ok", requires=[])])
    shutil.copy(HERE / "LinkSpec.v", provider / "Contract.v")
    (tree / "ProviderSpec.v").write_text(
        "From Specs Require LinkSpec. Definition provide := LinkSpec.provide. Definition accepted := provide.\n")
    consumer = register(tree, "consumer", """proof Consumer
statement Specs.LinkSpec.accepted
source proof
source targets/consumer
source targets/provider
contract LinkSpec targets/provider/Contract.v
contract ProviderSpec ProviderSpec.v
artifact consumer_bytes targets/consumer/consumer.wat
artifact provider_bytes targets/provider/provider.wat
""",
        [dict(id="consumer.own", statement="own", theorem="own_ok", requires=[], artifacts=["consumer_bytes"]),
         dict(id="consumer.forward", statement="compose", theorem="forward_ok",
              requires=["consumer.own", "provider.value"])])
    shutil.copy(HERE / "Consumer.v", consumer)
    shutil.copy(HERE / "initial.wat", consumer / "consumer.wat")
    subprocess.run(["./verify", "consumer"], cwd=tree, check=True)
    initial = replay(tree, "consumer", ["consumer.own"])
    assert list(initial["checked_wasm"]) == ["consumer_bytes"]

    shutil.copy(HERE / "provider.wat", provider)
    shutil.copy(HERE / "Provider.v", provider)
    provided = replay(tree, "provider", ["provider.value"])
    shutil.copy(HERE / "consumer.wat", consumer)
    with (consumer / "Consumer.v").open("a") as proof:
        proof.write((HERE / "Forward.v").read_text())
    linked = replay(tree, "consumer", ["consumer.own", "consumer.forward"])
    assert initial["checked_wasm"]["consumer_bytes"] != linked["checked_wasm"]["consumer_bytes"]
    assert linked["checked_wasm"]["provider_bytes"] == provided["checked_wasm"]["provider_bytes"]
    accept.check_dependencies(accept.load_config(tree), dict(provider=provided, consumer=linked))


with tempfile.TemporaryDirectory() as directory:
    run(Path(directory))
