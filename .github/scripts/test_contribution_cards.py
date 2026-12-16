import json
import unittest
from urllib.parse import unquote
from unittest.mock import patch

import contribution_cards as cards


CARD = dict(pull=43, handle="Ada", count=10)
PR = dict(merged_at="2026-12-10", base={"ref": "main"}, user={"login": "ada"})


class CardTests(unittest.TestCase):
    @patch.object(cards.urllib.request, "urlopen")
    def test_ledger_request_identifies_the_client(self, urlopen):
        revision = "a" * 40
        urlopen.return_value.__enter__.return_value.read.return_value = b'{"ingested":true,"cards":[]}'
        self.assertTrue(cards.ledger(revision)["ingested"])
        request, = urlopen.call_args.args
        self.assertEqual(request.full_url, f"{cards.SITE}/cards.json?revision={revision}")
        self.assertIn(f"https://github.com/{cards.REPO}", request.get_header("User-agent"))
        self.assertEqual(request.get_header("Accept"), "application/json")


    @patch.object(cards.time, "sleep")
    @patch.object(cards, "ledger")
    def test_ledger_lag_and_same_revision_rerun(self, ledger, sleep):
        completed = cards.timestamp("2026-12-16T12:00:00Z")
        ledger.side_effect = [OSError(), dict(ingested=False, replayedAt=None),
                              dict(ingested=True, replayedAt="2026-12-14T12:00:00Z", cards=[CARD])]
        self.assertEqual(cards.wait_for_credit(completed, "a"*40), [CARD])
        self.assertEqual(sleep.call_count, 2)

    @patch.object(cards, "github")
    def test_post_once_and_ignore_user_marker(self, gh):
        marker = dict(user={"login": "ada"}, body=cards.MARKER)
        gh.side_effect = [json.dumps(PR), json.dumps([[marker]]), "{}"]
        cards.publish(CARD)
        path, method, verb, flag, body = gh.call_args.args
        self.assertEqual((path, method, verb, flag), ("issues/43/comments", "--method", "POST", "-f"))
        self.assertIn("Bronze milestone", body)
        self.assertIn("/cards/43.png", body)
        marker["user"]["login"] = "github-actions[bot]"
        gh.side_effect = [json.dumps(PR), json.dumps([[], [marker]])]
        cards.publish(CARD)
        self.assertEqual(gh.call_count, 5)

    @patch.object(cards, "github")
    def test_no_unmerged_mismatched_or_unsafe_posts(self, gh):
        for update in (dict(merged_at=None), dict(user={"login": "other"}), dict(base={"ref": "dev"})):
            gh.return_value = json.dumps({**PR, **update})
            cards.publish(CARD)
        with self.assertRaises(ValueError):
            cards.publish(dict(CARD, handle="ada @everyone"))
        self.assertEqual(gh.call_count, 3)

    def test_share_caption_uses_count_and_original_pr(self):
        for ordinal in ("1st", "2nd", "3rd", "10th", "11th", "12th", "13th", "21st", "100th", "112th"):
            body = cards.comment(43, "Ada", int(ordinal[:-2]))
            text = body.split("intent/tweet?text=")[1].split(")")[0]
            self.assertEqual(unquote(text), (
                "I just made Ethereum a little more secure.\n"
                "Join the community movement at pqai-ethereum.org.\n\n"
                f"This is my {ordinal} contribution: pqai-ethereum.org/cards/43"
            ))
            self.assertIn("[Share on LinkedIn](https://pqai-ethereum.org/cards/43#linkedin)", body)
