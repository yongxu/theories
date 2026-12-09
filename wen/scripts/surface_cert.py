"""Encode the trie lexer, stack parser and surface round-trip proof in DCERT v1."""
from pathlib import Path

from phase4b_surface_lex import spelling_source
from phase4b_wire import V, Wire, elaborate, pi, prop

HERE = Path(__file__).resolve().parent
SRC = HERE / "cert_sources"
ROOT = "SurfaceMachine.tri_surface_roundtrip_total"

# The independent expected signature names the grammar operations without
# consulting the theorem declaration. The negative oracle is a false goal.
ORACLE = """
open SurfaceMachine
def SurfaceExpected : Prop :=
  ∀ (s : Surface) (g : Scope) (m : EntryMode) (ty : Option Ty) (e : Expr),
    CanonicalRepresentable g m ty e →
    ∃ t, print_S s g m e = Result.ok t ∧ parse_S s g m ty (fuel_bound t) t = Result.ok e
"""


def certificates():
    extra = (SRC / "SurfaceScope.lean").read_text() + spelling_source()
    extra += (SRC / "SurfaceTheorem.lean").read_text() + ORACLE
    wire = Wire()
    for decl in elaborate(SRC / "Surface.lean", [ROOT, "SurfaceExpected"], extra):
        if decl["name"] == "SurfaceExpected":
            goal = wire.goal(decl["body"])
            return wire.bundle(ROOT), goal, wire.goal(pi(prop, V(0))), ROOT
        wire.add_elaborated(decl)
    raise ValueError("Missing independent surface type")
