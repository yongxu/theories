"""Certificate for effect-indexed, scope-resolved erasure in Daoli-μCIC."""
from pathlib import Path

from phase4b_wire import C, V, Wire, app, lam, pi

SOURCE = Path(__file__).with_name("cert_sources") / "Taint.lean"
ROOT = "Erase.taint_preserved_across_erasure_and_lowering"


def expected_goal():
    # Context under the existential binder (innermost first): a, typed, e, Γ.
    anf = C("Erase.AnfExpr")
    result = C("Erase.Result")
    lowered = app(C("Erase.lower_all"), V(3), V(2))
    success = app(C("Eq", 1), result, lowered, app(C("Erase.Result.ok"), V(0)))
    source_effect = app(C("Erase.expr_eff"), V(3), V(2))
    target_effect = app(C("Erase.anf_eff"), V(0))
    preserved = app(C("Erase.le_taint"), source_effect, target_effect)
    witness = app(C("Exists", 1), anf, lam(anf, app(C("And"), success, preserved)))
    typed = app(C("Erase.WellTypedLowerable"), V(1), V(0))
    return pi(C("Erase.Scope"), pi(C("Erase.Expr"), pi(typed, witness)))


def certificates():
    from phase4b_wire import elaborate

    wire = Wire()
    for declaration in elaborate(SOURCE, [ROOT]):
        wire.add_elaborated(declaration)
    # Different, closed proposition, using the very same logical environment.
    wrong = pi(C("Erase.Scope"), pi(C("Erase.Expr"), C("False")))
    return wire.bundle(ROOT), wire.goal(expected_goal()), wire.goal(wrong), ROOT
