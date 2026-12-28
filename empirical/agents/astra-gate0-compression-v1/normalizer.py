#!/usr/bin/env python3
"""Canonical AST normalizer stripping docstrings, comments, and formatting tells.

Pure Python 3 stdlib only. Zero bare `assert` statements; zero float literals
or `float()` calls.
"""

from __future__ import annotations

import ast
import sys

sys.dont_write_bytecode = True


def _strip_docstrings(node: ast.AST) -> None:
    """Recursively remove docstring Expr(Constant(str)) nodes from module/class/func bodies."""
    if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
        if (
            node.body
            and isinstance(node.body[0], ast.Expr)
            and isinstance(node.body[0].value, ast.Constant)
            and isinstance(node.body[0].value.value, str)
        ):
            if len(node.body) > 1:
                node.body = node.body[1:]
            else:
                # Preserve syntactic validity of docstring-only stub bodies.
                node.body = [ast.Pass()]
    for child in ast.iter_child_nodes(node):
        _strip_docstrings(child)


def normalize_python_source(source: str) -> str:
    """Return canonical comment-free, docstring-free Python via `ast.unparse`."""
    tree = ast.parse(source)
    _strip_docstrings(tree)
    ast.fix_missing_locations(tree)
    return ast.unparse(tree) + "\n"
