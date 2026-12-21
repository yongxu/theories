import {libraryClaim} from './inquiry_plan.mjs';
import {makeMethod} from './method_record.mjs';
import {schema} from './reading.mjs';

export const libraryMethod = () => makeMethod('分路查验', libraryClaim());

// Fictional observations, in disclosure order. In particular the outcome
// is recorded separately, never supplied by the method under examination.
const sessions = [
  // 出声轨为主轨，主轨有声，备用轨有声，听见采访声
  [true,  true,  true,  true ],
  [false, true,  true,  true ],
  [true,  false, false, false],
  [false, false, false, false],
  [false, false, true,  true ],
  [false, true,  false, false],
  [true,  true,  false, true ],
  [true,  false, true,  false],
  [true,  true,  true,  false],
  // Chosen after inspecting the nine-row fit. Challenge the unchecked
  // volume on the backup branch. This is not a prospective measurement.
  [false, true,  true,  false],
];

export function audioClaim(stage = 0) {
  if (![0, 1, 2, 3, 4].includes(stage)) throw new RangeError('没有这一轮试播。');
  function snapshot(round) {
    const columns = [
      {id: 'track', label: '主轨有声'},
      {id: 'chosen', label: '选中主轨'},
      {id: 'backup', label: '备用轨有声'},
    ];
    if (round >= 3) columns.push({id: 'volume', label: '总音量已打开'});
    const rows = sessions.slice(0, [4, 8, 9, 9, 10][round]).map(([chosen, track, backup, answer], i) => {
      const values = {track, chosen, backup};
      if (round >= 3) values.volume = i < 8;
      return {id: 'take' + (i + 1), label: '第 ' + (i + 1) + ' 次试播', values, answer};
    });
    return {
      question: '只要主轨有声，就能听见采访声。', observer: '控台旁的场务',
      scope: '假想的试播。主轨和备用轨恰好选中一路，问扬声器当时有没有放出采访声。',
      columns, visible: [], rows,
    };
  }
  return {
    schema: 'wen-claim-v1', sentence: '只要「主轨有声」，就「能听见采访声」。', meaning: '能听见采访声',
    bundle: {schema, before: snapshot(Math.max(0, stage - 1)), current: snapshot(stage)},
  };
}

// A competing explanation proposed by the author, not inferred from rows.
// This comparison is only for the fully recorded nine- and ten-case example.
export function bothTracks({chosen, track, backup, volume}) {
  return volume && (chosen ? track : backup);
}
