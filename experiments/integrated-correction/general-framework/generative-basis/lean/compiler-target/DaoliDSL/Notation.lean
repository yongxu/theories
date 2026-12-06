/-!
# Daoli DSL Premise Notation (`Daoli.DSL.Notation`)

Strictly `Init`-only (zero `import Lean`) premise-telescope syntax (`prcPrem` / `前[…] ⊩`).
Imported by `DaoliDSL.lean`; never imported by `CompilerTarget`.
-/

namespace Daoli.DSL

declare_syntax_cat prcPrem
syntax "(" ident " : " term ")" : prcPrem
syntax "(" "_" " : " term ")" : prcPrem
syntax ident " : " term : prcPrem
syntax "_" " : " term : prcPrem
syntax term : prcPrem

declare_syntax_cat prcPremSeq
syntax prcPrem : prcPremSeq
syntax prcPrem ";" prcPremSeq : prcPremSeq

scoped syntax:10 (priority := high)
  "前[" "]" " ⊩ " term:10 : term
scoped syntax:10 (priority := high)
  "前[" prcPremSeq "]" " ⊩ " term:10 : term

scoped macro_rules
  | `(前[] ⊩ $c) => `($c)
  | `(前[($x:ident : $t:term)] ⊩ $c) => `(∀ ($x : $t), $c)
  | `(前[($x:ident : $t:term); $ps:prcPremSeq] ⊩ $c) => `(∀ ($x : $t), 前[$ps] ⊩ $c)
  | `(前[(_ : $t:term)] ⊩ $c) => `($t → $c)
  | `(前[(_ : $t:term); $ps:prcPremSeq] ⊩ $c) => `($t → (前[$ps] ⊩ $c))
  | `(前[$x:ident : $t:term] ⊩ $c) => `(∀ ($x : $t), $c)
  | `(前[$x:ident : $t:term; $ps:prcPremSeq] ⊩ $c) => `(∀ ($x : $t), 前[$ps] ⊩ $c)
  | `(前[_ : $t:term] ⊩ $c) => `($t → $c)
  | `(前[_ : $t:term; $ps:prcPremSeq] ⊩ $c) => `($t → (前[$ps] ⊩ $c))
  | `(前[$t:term] ⊩ $c) => `($t → $c)
  | `(前[$t:term; $ps:prcPremSeq] ⊩ $c) => `($t → (前[$ps] ⊩ $c))

end Daoli.DSL
