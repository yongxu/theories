import {formatClaim, parseClaim} from './claim_parse.mjs';

// Unmarked text has no explicit label boundaries. These cues can rule out
// a suggestion, never establish what the author meant.
function plain(part) {
  if (!/^\p{Script=Han}{2,500}$/u.test(part)) return false;
  if (/[只且或和与若但并而却则就才也又还除仅选]|如果|假如|一旦|即使|无论|不过|前提|限于/u.test(part)) return false;
  if (/[吗呢吧么谁怎哪何岂问否]|难道|究竟|到底/u.test(part)) return false;
  // A trailing negation can judge the whole assertion. Leave it to the
  // author, while keeping simple leading negatives like “不能公开” intact.
  if (/.[不没未]|^不(?!能|会|必)|未必|有误|错误/u.test(part)) return false;
  if (/[说疑非]|认为|声称|表示|据称|传闻|提到|主张/u.test(part)) return false;
  return !/(能|能够|可以|会|应当|必须|需要|允许|无法|应该|可能|已经|正在|不|的)$/u.test(part);
}

function unmarked(text) {
  const line = text.trim().replace(/。$/u, '');
  if (/[\r\n\v\f\u0085\u2028\u2029]/u.test(line)) return null;
  const pair = /^(只要|只有)([^，,]+)[，,]\s*(就|才)(.+)$/u.exec(line);
  let mode, condition, outcome;
  if (pair) {
    mode = pair[1] === '只要' ? 'if' : 'onlyIf';
    if (pair[3] !== (mode === 'if' ? '就' : '才')) return null;
    condition = pair[2].trim();
    outcome = pair[4].trim();
    // “只有票的观众” can start with 只 + 有票的观众. Do not consume 有.
    if (mode === 'onlyIf' && condition.includes('的')) return null;
    // Keep the modal in “才能…”. Don't peel 就 or 才 off 就业, 才华, etc.
    if (!/^(?:能|会|可|是|有|允许|无法|不能|不会|不必|没有)/u.test(outcome)) return null;
  } else {
    const parts = line.split('当且仅当');
    if (parts.length !== 2) return null;
    mode = 'iff';
    [outcome, condition] = parts.map(s => s.trim());
    // No opening connective delimits the assertion here. Suggest only
    // a short subject followed by a modal, not a surrounding commentary.
    if (!/^\p{Script=Han}{1,2}[能会可]/u.test(outcome)) return null;
  }
  if (!plain(condition) || !plain(outcome)) return null;
  return {mode, conditions: [condition], outcome};
}

/** A draft for explicit review. Never salvage a fragment of a malformed claim. */
export function suggestReading(text) {
  if (typeof text !== 'string') return null;
  try {
    if (/[「」]/u.test(text)) {
      const claim = parseClaim(text);
      return claim.choice ? null : claim;
    }
    const draft = unmarked(text);
    return draft && parseClaim(formatClaim(draft));
  } catch (error) {
    if (error instanceof SyntaxError) return null;
    throw error;
  }
}
