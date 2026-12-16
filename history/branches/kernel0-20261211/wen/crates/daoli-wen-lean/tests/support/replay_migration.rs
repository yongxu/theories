//! Compiled only by the ignored full-corpus test, after the migration merge.
use daoli_wen_port::migrate::measure;
use std::{
    collections::BTreeMap,
    env, fs,
    io::{BufWriter, Write},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(1);
    let ledger = fs::read(args.next().expect("migration ledger"))?;
    let m = measure(false)?;
    if m.json.as_bytes() != ledger {
        return Err("fresh migration differs from kernel_migration.json".into());
    }
    let rank: BTreeMap<_, _> = m.order.iter().enumerate().map(|(i, u)| (u, i)).collect();
    let admitted = m.admitted_library()?;
    let mut records: Vec<_> = admitted.iter().collect();
    records.sort_by_key(|r| (rank[&r.unit], r.index));
    let mut out = BufWriter::new(fs::File::create(args.next().expect("record file"))?);
    for record in records {
        write!(out, "{}\t{}", record.unit, record.index)?;
        for part in [&record.public, &record.hidden] {
            write!(out, "\t")?;
            for b in part {
                write!(out, "{b:02x}")?;
            }
        }
        writeln!(out)?;
    }
    out.flush()?;
    Ok(())
}
