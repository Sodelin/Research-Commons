#!/usr/bin/env python3
"""Validate the family graph, optionally checking pinned files in a Git clone."""
import argparse
import json
import re
import subprocess
from pathlib import Path, PurePosixPath

HEX40 = re.compile(r"^[0-9a-f]{40}$")
ALLOWED = {"checked", "checked-scoped", "checked-components", "checked-and-tested", "open"}

def audit(doc, repo):
    assert doc["format"] == "proof-language-family-v0"
    packages = {p["id"]: p for p in doc["packages"]}
    assert len(packages) == len(doc["packages"])
    active, visited, files = set(), set(), {}
    def visit(key):
        assert key in packages, f"unknown dependency: {key}"
        assert key not in active, f"cyclic dependency: {key}"
        if key in visited:
            return
        active.add(key)
        p = packages[key]
        assert p["status"] in ALLOWED and p["done"] and p["next"]
        assert len(p["files"]) == len(set(p["files"]))
        assert set(p["files"]) == set(p["blobs"])
        overrides = {f["path"]: f["commit"] for f in p.get("pinnedFiles", [])}
        assert overrides.keys() <= set(p["files"])
        for path in p["files"]:
            clean = PurePosixPath(path)
            assert not clean.is_absolute() and ".." not in clean.parts and "\\" not in path
            ref = overrides.get(path, p["commit"])
            blob = p["blobs"][path]
            assert HEX40.fullmatch(ref) and HEX40.fullmatch(blob)
            full = doc["root"] + "/" + path
            keypair = ref, full
            assert keypair not in files or files[keypair] == blob
            files[keypair] = blob
        for dep in p["requires"]:
            visit(dep)
        active.remove(key)
        visited.add(key)
    for key in packages:
        visit(key)
    assert len(files) == doc["coverage"]["validatedGitHubEntries"]
    if repo is not None:
        for (ref,path), blob in files.items():
            actual = subprocess.check_output(["git","-C",str(repo),"rev-parse",
                                              "--verify",ref+":"+path],text=True).strip()
            assert actual == blob, f"pin differs: {ref}:{path}"
    return len(packages), len(files)

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repo", type=Path, help="clone containing the pinned history")
    params = cli.parse_args()
    data = json.loads(Path(__file__).with_name("family-v0.json").read_text())
    p, f = audit(data, params.repo)
    print(f"OK: {p} families, {f} distinct file pins; " +
          ("verified in Git" if params.repo else "manifest structure checked"))
