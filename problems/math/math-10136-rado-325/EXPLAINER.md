# Breaking 12% on Rado's 1928 Map-Label & Square-Packing Problem (`math-10136-rado-325`)

## The problem

When Google Maps or Apple Maps zooms across a city, hundreds of street labels pile on top of each other. The layout engine has milliseconds to drop colliding boxes while keeping as much useful map area visible as possible. In 1928, Tibor Rado asked what fraction of covered area you can always save by picking non-overlapping squares. Over 98 years, the proved floor crept slowly to 11.79% using heavy calculus and tangled 3- or 4-square splits.

## What we did (high-level solution)

We broke past 12% for the first time with an exact fraction of 3/25 (12.00%), verified from scratch in Lean 4. Even better, the proof uses only pairs of squares and pure rational algebra with zero calculus. For map-label and tile-packing engineers, proving a stronger worst-case visibility floor using simple two-box local checks gives fast layout engines a cleaner geometric guarantee.

## Going deeper (how the proof works)

### What is verified and current PR status

We proved a new world-record lower bound on Tibor Rado's 1928 square covering constant: F(square) >= 3/25 = 12.00% (covering ratio 25/3 = 8.3333), valid for both closed and open squares. That beats Bereg, Dumitrescu, and Jiang's 2008 record (11.79%) by more than that record beat 1960. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/14. Submitted upstream on BOTH Unsolved Science PR #1940 (2,424 lines, 405 declarations, 3/3 green checks, awaiting merge): https://github.com/Okidoki9903/unsolved-science/pull/1940 and Left to Solve PR #148069 (2,574 lines with the greatest-area bridge theorem, check-proof green, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/148069.

### Step-by-step walkthrough

1. Reducing global 2D area to a local choice: strong induction on the number of squares reduces the 2D Lebesgue measure theorem to picking 1 or 2 non-overlapping squares whose neighbors cover at most 25/3 times the picked area, deleting those neighbors, and repeating. 2. Two-step forbidden strips: rescaling the largest square S_0 to [0, 1]^2, if S_0 alone fails the 25/3 test, its neighborhood box must be wider than sqrt(25/3). Assuming every non-overlapping pair {S_0, V} also fails turns anchor corners outside [-1, 2]^2 into forbidden points. 3. Pure rational algebra: four mirror-and-rotation symmetries, a staircase lemma, and a middle-rectangle lemma carve up to four disjoint empty strips out of the bounding box. Subtracting them leaves area under 25/3 across all 7 geometric cases via exact degree-2 rational identities (zero calculus, zero square roots).

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/14
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/math/math-10136-rado-325
- **Upstream Repos:** https://github.com/Okidoki9903/unsolved-science and https://github.com/lefttosolve2/open-math-agents
- **Upstream Unsolved Science PR (open, awaiting merge):** https://github.com/Okidoki9903/unsolved-science/pull/1940
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/148069

```bash
git clone https://github.com/Okidoki9903/unsolved-science.git
cd unsolved-science
git fetch origin pull/1940/head:pr-1940
git checkout pr-1940
lake build
```

Both self-contained Lean 4 proof files (`proof_unsolved_science.lean` and `proof_lefttosolve.lean`) are also archived in `Balllvin/no-more-guessing` under `problems/math/math-10136-rado-325/`.
