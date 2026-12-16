#![forbid(unsafe_code)]
use std::io::{self, BufRead, Write};
use wen_kernel_b::{frame::Request, journal::Journal, store::Store, Limits};

fn main() -> io::Result<()> {
    let mut args = std::env::args_os().skip(1);
    let mut journal = match (args.next(), args.next(), args.next()) {
        (None, None, None) => Some(Journal::open(".wen-kernel-b-store")?),
        (Some(flag), None, None) if flag == "--memory" => None,
        (Some(flag), Some(dir), None) if flag == "--journal" => Some(Journal::open(dir)?),
        _ => return Err(io::Error::new(io::ErrorKind::InvalidInput, "usage: wen-kernel-b [--journal DIRECTORY | --memory]")),
    };
    let mut memory = Store::default();
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    while !input.fill_buf()?.is_empty() {
        let request = Request::read_from(&mut input, Limits::default())?;
        let reply = match &mut journal {
            Some(j) => j.execute(&request)?,
            None => memory.run_request(&request).reply(),
        };
        output.write_all(&reply.wire().map_err(|_| io::Error::other("invalid checker reply"))?)?;
        output.flush()?;
    }
    Ok(())
}
