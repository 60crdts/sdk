// Sudoku puzzle generator. A grid is an array of 81 digits, row by row, 0 = empty.
// Candidate digits are kept as bitmasks: bit 0 is digit 1, bit 8 is digit 9.

const ALL = 0b111111111;

const UNITS = [];
for (let n = 0; n < 9; n++) {
  const nine = [...Array(9).keys()];
  UNITS.push(nine.map((k) => n * 9 + k)); // row
  UNITS.push(nine.map((k) => k * 9 + n)); // column
  UNITS.push(nine.map((k) => // 3x3 subgrid
    (Math.floor(n / 3) * 3 + Math.floor(k / 3)) * 9 + (n % 3) * 3 + (k % 3)));
}

const PEERS = Array.from({ length: 81 }, (_, i) => {
  const peers = new Set(UNITS.filter((unit) => unit.includes(i)).flat());
  peers.delete(i);
  return [...peers];
});

// Easy and medium need only singles: a cell with one possible digit, or a digit
// with one possible cell in a unit. Hard needs more than that, but never guessing.
// Extreme has 17 clues, the fewest possible. Such puzzles are far too rare to
// generate, so they come from the list in extreme.js.
// Test leaves a single cell empty, to try out what happens when a puzzle is solved.
const LEVELS = {
  easy: { clues: 40, advanced: false },
  medium: { clues: 31, advanced: false },
  hard: { clues: 26, advanced: true },
};

function countBits(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

function shuffle(items) {
  for (let i = items.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [items[i], items[j]] = [items[j], items[i]];
  }
  return items;
}

// Random complete grid, by backtracking on the cell with the fewest options
function randomSolution(grid = Array(81).fill(0)) {
  let best = -1;
  let bestOptions = null;
  for (let i = 0; i < 81; i++) {
    if (grid[i]) continue;
    const used = new Set(PEERS[i].map((p) => grid[p]));
    const options = [1, 2, 3, 4, 5, 6, 7, 8, 9].filter((d) => !used.has(d));
    if (!bestOptions || options.length < bestOptions.length) {
      best = i;
      bestOptions = options;
    }
  }
  if (best < 0) return grid;
  for (const digit of shuffle(bestOptions)) {
    grid[best] = digit;
    if (randomSolution(grid)) return grid;
  }
  grid[best] = 0;
  return null;
}

// Goes as far as deduction alone can. Returns the options left for each cell and
// the number of cells not filled in. A cell without options means a contradiction.
function deduce(puzzle, advanced) {
  const options = Array(81).fill(ALL);
  const placed = Array(81).fill(false);
  let left = 81;

  function place(i, bit) {
    options[i] = bit;
    placed[i] = true;
    left--;
    for (const p of PEERS[i]) options[p] &= ~bit;
  }

  function placeSingles() {
    let changed = false;
    for (let i = 0; i < 81; i++) {
      if (!placed[i] && countBits(options[i]) === 1) {
        place(i, options[i]);
        changed = true;
      }
    }
    for (const unit of UNITS) {
      for (let bit = 1; bit <= ALL; bit <<= 1) {
        const spots = unit.filter((i) => options[i] & bit);
        if (spots.length === 1 && !placed[spots[0]]) {
          place(spots[0], bit);
          changed = true;
        }
      }
    }
    return changed;
  }

  function removeOptions(cells, mask) {
    let changed = false;
    for (const i of cells) {
      if (options[i] & mask) {
        options[i] &= ~mask;
        changed = true;
      }
    }
    return changed;
  }

  function narrowOptions() {
    let changed = false;
    for (const unit of UNITS) {
      // A digit's only spots in this unit all share another unit
      for (let bit = 1; bit <= ALL; bit <<= 1) {
        const spots = unit.filter((i) => options[i] & bit);
        if (spots.length < 2 || spots.length > 3) continue;
        for (const other of UNITS) {
          if (other === unit || !spots.every((i) => other.includes(i))) continue;
          if (removeOptions(other.filter((i) => !spots.includes(i)), bit)) changed = true;
        }
      }
      // Two cells share the same two options
      for (const a of unit) {
        if (countBits(options[a]) !== 2) continue;
        const pair = unit.filter((i) => options[i] === options[a]);
        if (pair.length !== 2) continue;
        if (removeOptions(unit.filter((i) => !pair.includes(i)), options[a])) changed = true;
      }
    }
    return changed;
  }

  puzzle.forEach((digit, i) => { if (digit) place(i, 1 << (digit - 1)); });
  while (left && (placeSingles() || (advanced && narrowOptions())));
  return { options, left };
}

// True if the puzzle can be finished by deduction alone. Every step is forced,
// so this also proves that the puzzle has exactly one solution.
function solvableByLogic(puzzle, advanced) {
  return deduce(puzzle, advanced).left === 0;
}

// The completed grid, or null if there is none. Guesses only when deduction is stuck.
function solve(puzzle) {
  const { options, left } = deduce(puzzle, true);
  if (options.includes(0)) return null;
  const toDigit = (mask) => (countBits(mask) === 1 ? Math.log2(mask) + 1 : 0);
  const grid = options.map(toDigit);
  if (left === 0) return grid;

  let best = -1;
  options.forEach((mask, i) => {
    if (!grid[i] && (best < 0 || countBits(mask) < countBits(options[best]))) best = i;
  });
  for (let digit = 1; digit <= 9; digit++) {
    if (!(options[best] & (1 << (digit - 1)))) continue;
    grid[best] = digit;
    const solution = solve(grid);
    if (solution) return solution;
  }
  return null;
}

// Rearranges a puzzle in ways that keep it equally hard with one solution: swaps
// digits, rows within a band, columns within a stack, whole bands and stacks, and
// rows with columns. One listed puzzle can so appear in a huge number of forms.
function disguise(puzzle) {
  const digits = [0, ...shuffle([1, 2, 3, 4, 5, 6, 7, 8, 9])];
  const lines = () => shuffle([0, 1, 2]).flatMap((band) =>
    shuffle([0, 1, 2]).map((line) => band * 3 + line));
  const rows = lines();
  const columns = lines();
  const flip = Math.random() < 0.5;
  return puzzle.map((_, i) => {
    const row = rows[Math.floor(i / 9)];
    const column = columns[i % 9];
    return digits[puzzle[flip ? column * 9 + row : row * 9 + column]];
  });
}

function generatePuzzle(levelName) {
  if (levelName === "test") {
    const puzzle = randomSolution();
    puzzle[Math.floor(Math.random() * 81)] = 0;
    return puzzle;
  }
  if (levelName === "extreme") {
    const line = EXTREME_PUZZLES[Math.floor(Math.random() * EXTREME_PUZZLES.length)];
    return disguise([...line].map((c) => (c === "." ? 0 : Number(c))));
  }
  const { clues, advanced } = LEVELS[levelName];
  for (;;) {
    const puzzle = randomSolution();
    let count = 81;
    for (const i of shuffle([...Array(81).keys()])) {
      if (count === clues) break;
      const digit = puzzle[i];
      puzzle[i] = 0;
      if (solvableByLogic(puzzle, advanced)) count--;
      else puzzle[i] = digit;
    }
    // Try again if too many clues are left, or a hard puzzle turned out simple
    if (count === clues && !(advanced && solvableByLogic(puzzle, false))) return puzzle;
  }
}
