# Stronger Fair-Splitting Guarantee for Shifts, Rooms & Heirlooms (`fair-10028-ordinal-mms`)

## The problem

When hospitals split holiday shifts or roommates pick bedrooms without cash, you cannot saw a shift or a room in half. One fair benchmark lets each person imagine dividing everything into equal-looking piles and guarantees they get at least their worst pile. Fewer piles mean a bigger guaranteed share. Until now, the best general math rule wasted extra piles on most group sizes and relied on messy multi-step setup.

## What we did (high-level solution)

We proved a tighter universal guarantee in Lean 4: n people need at most ceil((4n - 1)/3) piles, saving up to 3 wasted piles. Even better, it runs via one direct bag-filling rule with zero messy preprocessing. Shift schedulers and fair-splitting apps like Spliddit can drop brittle workarounds and give groups a stronger worst-case floor.

## Going deeper (how the proof works)

### What is verified and current PR status

We machine-checked one universal Lean 4 theorem (OrdinalMMS4n1.exists_ordinal_mms_allocation) for every group size n >= 1 and any nonnegative additive valuations: a complete 1-out-of-ceil((4n - 1)/3) maximin share (MMS) allocation always exists. For example, 7 people get at least 1-out-of-9 piles (up from 1-out-of-10) and 10 people get 1-out-of-13 (up from 1-out-of-15). This strictly beats min(floor(3n/2), 4*ceil(n/3)) for every n >= 7 not divisible by 3. All 1,652 lines and 195 declarations compile in Lean 4.36.0 with zero sorry. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/13. Upstream Unsolved Science PR (3/3 checks green, awaiting merge): https://github.com/Okidoki9903/unsolved-science/pull/1969.

### Step-by-step walkthrough

1. Sorting items cleanly: we scale each person's valuations so their fair 1-out-of-d share equals 1, pad with zero-value items if needed, and sort items from largest to smallest via the Bouveret-Lemaitre (2016) ordered-instance reduction. 2. One five-piece scoring curve: we define a 5-piece linear function H_beta controlled by one cutoff beta between 1/3 and 1/2, giving extra weight to medium and large items. A universal bin-packing inequality proves the total H_beta score stays high across every valid d-pile split. 3. Direct reverse-paired bag-filling: choosing beta from the top pile by one closed-form rule proves that pairing big items from the front with small items from the back until someone claims a bag never runs dry before everyone gets a fair bundle.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/13
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/economics/fair-10028-ordinal-mms
- **Upstream Repo:** https://github.com/Okidoki9903/unsolved-science
- **Upstream Unsolved Science PR (open, awaiting merge):** https://github.com/Okidoki9903/unsolved-science/pull/1969

```bash
git clone https://github.com/Okidoki9903/unsolved-science.git
cd unsolved-science
git fetch origin pull/1969/head:pr-1969
git checkout pr-1969
lake build
```

You can also inspect the complete self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/economics/fair-10028-ordinal-mms/proof.lean`.
