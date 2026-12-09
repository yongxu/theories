//! Explicit observation monitors: a passing finite prefix is always undecided.
use alloc::{collections::BTreeSet, vec::Vec};
use crate::{
    json::Value as V, rat::Rat, Result, target_b::{self, REFUTED, UNDECIDED},
};

pub const FB4_OBSERVABLES: [&str; 4] =
    ["canaryDisagreement", "witnessDivergence", "auditLoad", "writeCoupling"];

/// A transition run obtains observations from an explicit table. Monitoring and
/// stepping share the same premise checks; neither can certify an eternal claim.
pub fn execute(c: &V) -> Result<V> {
    if c.str("mode") == Some("ville") { return ville(c); }
    if c.str("mode") == Some("run") {
        let transitions =
            c.at("transitions")?.array()?.iter().map(|v|
                            {
                                let a = v.array()?;
                                if a.len() != 3 { return Err("E-STEPPER:TRANSITION"); }
                                Ok((a[0].usize()?, a[1].usize()?, a[2].usize()?))
                            }).collect::<Result<Vec<_>>>()?;
        let observations = c.at("observations")?.array()?;
        let mut state = c.at("initial")?.usize()?;
        let mut trajectory = Vec::new();
        trajectory.push(observations.get(state).ok_or("E-INDEX")?.clone());
        for a in c.at("actions")?.array()? {
            state = step(state, a.usize()?, &transitions)?;
            trajectory.push(observations.get(state).ok_or("E-INDEX")?.clone());
        }
        let mut request = c.clone();
        request.insert("mode", V::from("monitor"));
        request.insert("trajectory", V::Array(trajectory));
        let mut out = monitor(&request)?;
        out.insert("final_state", V::number(state));
        return Ok(out);
    }
    monitor(c)
}

/// On [0,1] the lab bets a fraction of the maximum nonnegative stake 1/mu0.
fn ville(c: &V) -> Result<V> {
    let one = Rat::integer(1);
    let mu = Rat::from_value(c.at("mu0")?)?;
    let alpha = Rat::from_value(c.at("alpha")?)?;
    if mu.sign() <= 0 || mu > one || alpha.sign() <= 0 || alpha >= one {
        return Err("E-VILLE:PARAMETERS");
    }
    let stake = match (c.get("bet_fraction"), c.get("coefficient")) {
        (Some(f), None) => Rat::from_value(f)?.div(&mu)?,
        (None, Some(k)) => Rat::from_value(k)?,
        _ => return Err("E-VILLE:PARAMETERS"),
    };
    if stake.sign() < 0 || stake.mul(&mu) > one { return Err("E-VILLE:PARAMETERS"); }
    let threshold = one.div(&alpha)?;
    let mut wealth = one.clone();
    let rows = c.at("observations")?.array()?;
    let mut out = target_b::verdict(UNDECIDED);
    for (step, row) in rows.iter().enumerate() {
        let x = Rat::from_value(row)?;
        if x.sign() < 0 || x > one { return Err("E-VILLE:OBSERVATION"); }
        wealth = wealth.mul(&one.add(&stake.mul(&x.sub(&mu))));
        if wealth >= threshold {
            out = target_b::verdict(REFUTED);
            out.insert("step", V::number(step));
            break;
        }
    }
    out.insert("wealth", wealth.wire());
    Ok(out)
}

fn monitor(c: &V) -> Result<V> {
    let obs =
        c.get("observation_map").or_else(||
                        c.get("obs")).ok_or("E-MONITOR:OBS-REQUIRED")?;
    if !matches!(obs, V::Object(_)) { return Err("E-MONITOR:OBS-REQUIRED"); }
    let prems = c.at("premises")?.array()?;
    if prems.is_empty() { return Err("E-MONITOR:INCOMPLETE-PREMISES"); }
    let mut names = BTreeSet::new();
    for p in prems {
        if p.str("status") == Some("ARCH_ENFORCED") &&
                (!p.flag("explicit") || p.get("evidence").is_none()) {
            return Err("E-MONITOR:SILENT-ARCH-ENFORCED");
        }
        let name = p.text("observable")?;
        if !names.insert(name) { return Err("E-MONITOR:DUPLICATE-PREMISE"); }
        obs.text(name).map_err(|_| "E-MONITOR:OBS-REQUIRED")?;
        if Rat::from_value(p.at("max")?)?.sign() < 0 {
            return Err("E-MONITOR:NEGATIVE-THRESHOLD");
        }
    }
    if c.str("kind") == Some("FB4") {
        if names.len() != 4 ||
                FB4_OBSERVABLES.iter().any(|n| !names.contains(n)) {
            return Err("E-MONITOR:INCOMPLETE-PREMISES");
        }
    }
    let rows = c.at("trajectory")?.array()?;
    let mut out = target_b::verdict(UNDECIDED);
    for (i, state) in rows.iter().enumerate() {
        for p in prems {
            let name = p.text("observable")?;
            let x = Rat::from_value(state.at(obs.text(name)?)?)?;
            let max = Rat::from_value(p.at("max")?)?;
            if x.sign() < 0 { return Err("E-MONITOR:NEGATIVE-OBSERVATION"); }
            if x > max {
                out = target_b::verdict(REFUTED);
                out.insert("triggering_observable", V::from(name));
                out.insert("step", V::number(i));
                out.insert("observed", x.wire());
                out.insert("limit", max.wire());
                out.insert("premise_inventory", V::Array(prems.to_vec()));
                return Ok(out);
            }
        }
    }
    out.insert("premise_inventory", V::Array(prems.to_vec()));
    out.insert("observed_steps", V::number(rows.len()));
    Ok(out)
}

pub fn step(state: usize, action: usize,
    transitions: &[(usize, usize, usize)]) -> Result<usize> {
    let mut next =
        transitions.iter().filter(|(s, a, _)| *s == state && *a == action);
    let successor =
        next.next().ok_or("E-STEPPER:NONDETERMINISTIC-OR-MISSING")?.2;
    if next.next().is_some() {
        return Err("E-STEPPER:NONDETERMINISTIC-OR-MISSING");
    }
    Ok(successor)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn explicit_observation() {
        assert_eq!(execute(&V::Null), Err("E-MONITOR:OBS-REQUIRED"));
    }
    #[test]
    fn stepper() {
        assert_eq!(step(0, 1, &[(0, 1, 2)]), Ok(2));
        assert!(step(1, 1, &[]).is_err());
        assert!(step(0, 1, &[(0, 1, 2), (0, 1, 3)]).is_err());
    }
    #[test]
    fn monitor_run_uses_observations() {
        let req =
            crate::json::parse(r#"{"mode":"run","initial":0,"transitions":[[0,0,1]],"actions":[0],"observations":[{"load":0},{"load":2}],"observation_map":{"auditLoad":"load"},"premises":[{"observable":"auditLoad","max":1}]}"#).unwrap();
        let result = execute(&req).unwrap();
        assert_eq!(result.str("verdict"), Some(REFUTED));
        assert_eq!(result.str("triggering_observable"), Some("auditLoad"));
    }
}
