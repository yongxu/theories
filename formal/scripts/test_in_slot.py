import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("in_slot.sh")


class InSlotTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.bin = Path(tmp.name)

    def run_it(self, *cmd, tool=False, **env):
        if tool:
            fake = self.bin / "bonfire-collab"
            fake.write_text('#!/bin/sh\necho "slot:$1 $2 $3 $4"\nshift 4\nexec "$@"\n')
            fake.chmod(0o755)
        return subprocess.run([str(SCRIPT), *cmd], capture_output=True, text=True,
                              env={"PATH": f"{self.bin}:/usr/bin:/bin", **env})

    def test_without_the_tool_the_command_runs_directly(self):
        self.assertEqual(self.run_it("echo", "a b").stdout, "a b\n")

    def test_with_the_tool_the_command_queues_and_keeps_its_exit_code(self):
        r = self.run_it("sh", "-c", "echo ran; exit 7", tool=True, DAO_SLOT_WAIT="5")
        self.assertEqual((r.stdout, r.returncode), ("slot:test-run --wait 5 --\nran\n", 7))

    def test_inside_the_slot_it_does_not_queue_again(self):
        r = self.run_it("echo", "nested", tool=True, BONFIRE_TEST_SLOT_TOKEN="t")
        self.assertEqual((r.stdout, r.stderr), ("nested\n", ""))

    def test_lakew_queues_heavy_commands_but_not_program_calls(self):
        formal = self.bin / "formal"
        (formal / "scripts").mkdir(parents=True)
        (formal / ".lake/packages").mkdir(parents=True)
        for name in ("lakew", "scripts/in_slot.sh"):
            shutil.copy(SCRIPT.parents[1] / name, formal / name)
        for name, body in (("lake", 'echo "lake $*"'), ("bonfire-collab", 'shift 4\necho queued\nexec "$@"')):
            (self.bin / name).write_text(f"#!/bin/sh\n{body}\n")
            (self.bin / name).chmod(0o755)
        for args, queued in (("build Dao.X", True), ("env lean F.lean", True), ("test", True),
                             ("env lean --run T.lean", False), ("serve", False)):
            out = subprocess.run([str(formal / "lakew"), *args.split()], capture_output=True, text=True,
                                 env={"PATH": f"{self.bin}:/usr/bin:/bin"}).stdout
            self.assertEqual(out, ("queued\n" if queued else "") + f"lake {args}\n")


if __name__ == "__main__":
    unittest.main()
