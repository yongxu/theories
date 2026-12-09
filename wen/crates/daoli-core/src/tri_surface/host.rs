//! Host bindings are explicit; importing a host theorem does not add it to the wasm kernel.
use super::*;
pub(super) fn lean(ast: &V) -> R<String> {
    enum W<'a> { Visit(&'a V), Done(&'a V, usize), }
    let mut todo = vec![W::Visit(ast)];
    let mut vals: Vec<String> = vec![];
    while let Some(t) = todo.pop() {
        match t {
            W::Visit(e) => {
                let n = node(e);
                match n.str("tag") {
                    Some("Global") => {
                        let id = n.str("id").unwrap_or("");
                        if !matches!(id,"Φ"|"ρ"|"σ") {
                            return Err(err("E-UNSUPPORTED-LOWERING", Span::default()));
                        }
                        vals.push(id.into());
                    }
                    Some("Telescope") => {
                        let pre = n.list("premises");
                        todo.push(W::Done(e, pre.len() + 1));
                        todo.push(W::Visit(n.get("conclusion").unwrap()));
                        for p in pre.iter().rev() {
                            todo.push(W::Visit(p.get("proposition").unwrap()));
                        }
                    }
                    Some("Apply") => {
                        let aa: Vec<_> =
                            args(e).into_iter().filter(|(r, _)|
                                        *r != "scale").collect();
                        todo.push(W::Done(e, aa.len()));
                        for (_, a) in aa.into_iter().rev() {
                            todo.push(W::Visit(a));
                        }
                    }
                    _ =>
                        return Err(err("E-UNSUPPORTED-LOWERING", Span::default())),
                }
            }
            W::Done(e, n) => {
                let xs = vals.split_off(vals.len() - n);
                let result =
                    if node(e).str("tag") == Some("Telescope") {
                        xs.join(" → ")
                    } else {
                        let op = opname(e);
                        if xs.len() != 2 {
                            return Err(err("E-ARITY", Span::default()));
                        }
                        match op {
                            "SupportLe" =>
                                format!("SupportLe {}.mat {}.mat",xs[0],xs[1]),
                            "RelEnt" => format!("umegakiRelEnt {} {}",xs[0],xs[1]),
                            "KrausChannel.applyDensity" =>
                                format!("({}.applyDensity {})",xs[0],xs[1]),
                            "core.le" => format!("{} ≤ {}",xs[0],xs[1]),
                            _ =>
                                return Err(err("E-UNSUPPORTED-LOWERING", Span::default())),
                        }
                    };
                vals.push(result);
            }
        }
    }
    let goal = vals.pop().ok_or_else(|| err("E-SYNTAX", Span::default()))?;
    Ok(format!("-- Host-only Umegaki binding; external standard-axiom profile, never a wasm proof.\nimport UmegakiDPI.Core\nopen QuantumOperatorLayer UmegakiDPI\ntheorem delegated_goal {{ι m n : Type*}} [Fintype ι]\n    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]\n    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) :\n    {goal} := by\n  intro hsupp\n  exact umegakiRelEnt_dpi_kraus Φ ρ σ hsupp\n#print axioms delegated_goal\n"))
}
