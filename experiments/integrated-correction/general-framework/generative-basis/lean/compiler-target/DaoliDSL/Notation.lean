/-!
# Daoli DSL Premise Notation (`Daoli.DSL.Notation`)

Strictly `Init`-only (zero `import Lean`) premise-telescope syntax (`prcPrem` / `前[…] ⊩`).
Imported by `DaoliDSL.lean`; never imported by `CompilerTarget`.
-/

namespace Daoli.DSL

declare_syntax_cat prcPrem
syntax "(" Lean.binderIdent " : " term ")" : prcPrem
syntax Lean.binderIdent " : " term : prcPrem
syntax term : prcPrem

scoped syntax:10 (priority := high)
  "前[" sepBy(prcPrem, ";") "]" " ⊩ " term:10 : term

scoped macro_rules
  | `(前[$ps:prcPrem;*] ⊩ $c) => do
    let mut body := c
    for p in ps.getElems.reverse do
      match p with
      | `(prcPrem| ($x:ident : $t:term))
      | `(prcPrem| $x:ident : $t:term) => body ← `(∀ ($x : $t), $body)
      | `(prcPrem| (_ : $t:term))
      | `(prcPrem| _ : $t:term) => body ← `($t → $body)
      | `(prcPrem| $t:term) => body ← `($t → $body)
      | _ => Lean.Macro.throwUnsupported
    return body

end Daoli.DSL
