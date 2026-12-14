/-
Copyright (c) 2026 TCSlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TCSlib.KikuchiLDC.LDC.Defs
import TCSlib.KikuchiLDC.LDC.Decomposition
import TCSlib.BooleanAnalysis.DecisionTree

/-!
# Faithful statements for the Kikuchi LDC lower bound

Statements of the results of [AGKM23] as the paper states them, all proved by `sorry`.
The theorems of the same names in the sibling files state weaker claims (see each
docstring); these are the statements their proofs should eventually establish.

`NormalLDC` stores only the matchings, so the decoding condition is supplied separately
by `Decodes`.

## Main definitions

* `KikuchiLDC.Faithful.Decodes`: the decoding condition of a normally decodable code.
* `KikuchiLDC.Faithful.NormalLDCq`: a `q`-query normally decodable code.
* `KikuchiLDC.Faithful.xorValRaw`, `KikuchiLDC.Faithful.derivedVal`,
  `KikuchiLDC.Faithful.twoXorVal`: values of the 3-XOR, derived 4-XOR and 2-XOR polynomials.
* `KikuchiLDC.Faithful.Linked`: the relation `S ↔^{C,C'} T` behind the Kikuchi matrix.
* `KikuchiLDC.Faithful.kikuchiBlock`, `KikuchiLDC.Faithful.kikuchiRow`: the matrices
  `B^{(i,C,C')}` and `Bᵢ`; `KikuchiLDC.Faithful.IsPruning` and
  `KikuchiLDC.Faithful.prunedMatrix`: the pruned matrix `A`.
* `KikuchiLDC.Faithful.LDC`: a `(q, δ, ε)`-locally decodable code with an adaptive decoder.
* `KikuchiLDC.Faithful.MatrixKhintchine`: matrix Khintchine for Rademacher series, as a
  named hypothesis.

## Main results

* `KikuchiLDC.Faithful.main_theorem_ldc_lower_bound`
* `KikuchiLDC.Faithful.even_q_ldc_lower_bound`
* `KikuchiLDC.Faithful.high_value_observation`
* `KikuchiLDC.Faithful.hypergraph_decomposition`
* `KikuchiLDC.Faithful.two_xor_refutation`
* `KikuchiLDC.Faithful.three_xor_refutation`
* `KikuchiLDC.Faithful.cauchy_schwarz_trick`
* `KikuchiLDC.Faithful.linked_pair_count`
* `KikuchiLDC.Faithful.row_bound_le_two_d`
* `KikuchiLDC.Faithful.spectral_norm_bound`
* `KikuchiLDC.Faithful.spectral_certificate_bound`
* `KikuchiLDC.Faithful.normal_form_reduction`

## References

* [AGKM23] O. Alrabiah, V. Guruswami, P. Kothari, P. Manohar, *A near-cubic lower bound for
  3-query locally decodable codes from semirandom CSP refutation*, arXiv:2308.15403.
* [Tro15] J. A. Tropp, *An introduction to matrix concentration inequalities*,
  arXiv:1501.01571.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

noncomputable section

namespace KikuchiLDC.Faithful

/-- The `±1` value of a bit: `false` is `1` and `true` is `-1`. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- The uniform average of `f` over all `b ∈ {0,1}^k`. -/
def avg {k : ℕ} (f : (Fin k → Bool) → ℝ) : ℝ := (∑ b, f b) / (2 : ℝ) ^ k

/-- The decoding condition of a normally decodable code [AGKM23, Def. 2.3]: for every message
index `i` and every hyperedge `C ∈ Hᵢ`, the bit `bᵢ` equals `∏_{v ∈ C} code(b)_v` for at least
a `1/2 + ε` fraction of messages `b`. -/
def Decodes {k n : ℕ} (L : NormalLDC k n) (code : (Fin k → Bool) → Fin n → Bool) : Prop :=
  ∀ i, ∀ C ∈ L.matching i,
    (1 / 2 + L.epsilon) * (2 : ℝ) ^ k ≤
      ((univ.filter fun b : Fin k → Bool => sgn (b i) = ∏ v ∈ C, sgn (code b v)).card : ℝ)

/-- A `q`-query normally decodable code [AGKM23, Def. 2.3 with `3` replaced by `q`]: `q`-uniform
matchings `Hᵢ` with at least `δn` hyperedges each, together with a code satisfying the decoding
condition. -/
structure NormalLDCq (q k n : ℕ) where
  /-- The matching `Hᵢ` for message bit `i`. -/
  matching : Fin k → Hypergraph n
  /-- Each matching is `q`-uniform. -/
  uniform : ∀ i, (matching i).IsUniform q
  /-- Each `Hᵢ` is a matching. -/
  isMatching : ∀ i, (matching i).IsMatching
  /-- The density `δ`. -/
  delta : ℝ
  delta_pos : 0 < delta
  /-- The advantage `ε`. -/
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  /-- Each matching has at least `δn` hyperedges. -/
  matching_size : ∀ i, delta * n ≤ (matching i).card
  /-- The encoding map. -/
  code : (Fin k → Bool) → Fin n → Bool
  /-- The decoding condition. -/
  decodes : ∀ i, ∀ C ∈ matching i,
    (1 / 2 + epsilon) * (2 : ℝ) ^ k ≤
      ((univ.filter fun b : Fin k → Bool => sgn (b i) = ∏ v ∈ C, sgn (code b v)).card : ℝ)

/-- **High-value observation** [AGKM23, eq. (1)]: for a normally decodable code,
the expected value `𝔼_b[val(ψ_b)]` of the normalized 3-XOR polynomial is at least `2ε`.

**Proof sketch.** Evaluate each polynomial at the signed encoding of its message. The
maximum is at least this evaluation. Each edge contributes `1` on a successful decoding and
`−1` on a failure, so its sum over messages is at least `2ε` times the number of messages.
Summing over all edges and dividing by the number of edges and messages gives the result. -/
theorem high_value_observation {k n : ℕ} (L : NormalLDC k n)
    (code : (Fin k → Bool) → Fin n → Bool) (hdec : Decodes L code)
    (hm : 0 < L.totalConstraints) :
    2 * L.epsilon ≤ avg fun b => L.xorVal fun i => sgn (b i) := by
  classical
  let m : ℝ := L.totalConstraints
  let N : ℝ := (2 : ℝ) ^ k
  let encode (b : Fin k → Bool) (v : Fin n) := sgn (code b v)
  let term (b : Fin k → Bool) (x : Fin n → ℤ) (i : Fin k) (C : Finset (Fin n)) : ℝ :=
    (sgn (b i) : ℝ) * (assignment_prod x C : ℝ)
  have hm' : 0 < m := Nat.cast_pos.mpr hm
  have hN : 0 < N := by
    change 0 < (2 : ℝ) ^ k
    positivity
  have hSign (a : Bool) : IsPMOne (sgn a) := by
    cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hCounts : (∑ i : Fin k, ((L.matching i).card : ℝ)) = m ∧
      ((univ : Finset (Fin k → Bool)).card : ℝ) = N := by
    constructor
    · change _ = ((∑ i : Fin k, (L.matching i).card : ℕ) : ℝ)
      rw [Nat.cast_sum]
    · simp [N]
  -- A signed constraint is the indicator of successful decoding, rescaled to ±1.
  have hTerm (b : Fin k → Bool) (x : Fin n → ℤ) (hx : ∀ v, IsPMOne (x v))
      (i : Fin k) (C : Finset (Fin n)) :
      term b x i C = if sgn (b i) = assignment_prod x C then 1 else -1 := by
    have hProduct (D : Finset (Fin n)) : IsPMOne (∏ v ∈ D, x v) := by
      change (∏ v ∈ D, x v) = 1 ∨ (∏ v ∈ D, x v) = -1
      induction D using Finset.induction_on with
      | empty => exact Or.inl (prod_empty)
      | @insert v D hv ih =>
        rw [prod_insert hv]
        rcases hx v with h | h <;> rcases ih with hD | hD <;> norm_num [h, hD]
    have hP : IsPMOne (assignment_prod x C) := hProduct C
    dsimp only [term]
    rcases hSign (b i) with h | h <;> rcases hP with hp | hp <;> norm_num [h, hp]
  have hPoly (b : Fin k → Bool) (x : Fin n → ℤ) :
      L.xorPoly (fun i => sgn (b i)) x = (∑ i, ∑ C ∈ L.matching i, term b x i C) / m := by
    change (1 / m) * (∑ i, (sgn (b i) : ℝ) *
      ∑ C ∈ L.matching i, (assignment_prod x C : ℝ)) = _
    rw [one_div_mul_eq_div]
    congr 1
    exact sum_congr rfl (fun i _ => mul_sum _ _ _)
  -- The signed encoding is one of the assignments available to the maximum.
  have hMax (b : Fin k → Bool) :
      L.xorPoly (fun i => sgn (b i)) (encode b) ≤ L.xorVal (fun i => sgn (b i)) := by
    let vals (x : Fin n → ℤ) : ℝ :=
      ⨆ _ : ∀ v, IsPMOne (x v), L.xorPoly (fun i => sgn (b i)) x
    have hBdd : BddAbove (Set.range vals) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      change (⨆ _ : ∀ v, IsPMOne (x v), L.xorPoly (fun i => sgn (b i)) x) ≤ 1
      by_cases hx : ∀ v, IsPMOne (x v)
      · rw [ciSup_pos hx, hPoly, div_le_iff₀ hm', one_mul, ← hCounts.1]
        refine sum_le_sum fun i _ => ?_
        calc
          _ ≤ ∑ C ∈ L.matching i, (1 : ℝ) := by
            refine sum_le_sum fun C _ => ?_
            rw [hTerm b x hx]
            split <;> norm_num
          _ = _ := by simp
      · letI : IsEmpty (∀ v, IsPMOne (x v)) := ⟨hx⟩
        rw [Real.iSup_of_isEmpty]
        norm_num
    have hx : ∀ v, IsPMOne (encode b v) := fun v => hSign (code b v)
    have hValue : vals (encode b) = L.xorPoly (fun i => sgn (b i)) (encode b) :=
      ciSup_pos hx
    change _ ≤ ⨆ x, vals x
    rw [← hValue]
    exact le_ciSup hBdd _
  -- Apply the decoding guarantee edge by edge, then sum before normalizing.
  have hEdge (i : Fin k) (C : Finset (Fin n)) (hC : C ∈ L.matching i) :
      2 * L.epsilon * N ≤ ∑ b, term b (encode b) i C := by
    let success (b : Fin k → Bool) := sgn (b i) = assignment_prod (encode b) C
    have hDecode : (1 / 2 + L.epsilon) * N ≤
        ((univ.filter success).card : ℝ) := hdec i C hC
    have hCount : (∑ b, if success b then (1 : ℝ) else 0) =
        ((univ.filter success).card : ℝ) := by
      rw [← sum_filter]
      simp
    have hRewrite (b : Fin k → Bool) :
        term b (encode b) i C = 2 * (if success b then (1 : ℝ) else 0) - 1 := by
      rw [hTerm b (encode b) (fun v => hSign (code b v))]
      change (if success b then (1 : ℝ) else -1) = _
      by_cases h : success b <;> norm_num [h]
    simp_rw [hRewrite]
    rw [sum_sub_distrib, ← mul_sum, hCount]
    simp only [sum_const, nsmul_eq_mul, mul_one, hCounts.2]
    linarith
  have hTotal :
      2 * L.epsilon * N * m ≤ ∑ b, ∑ i, ∑ C ∈ L.matching i, term b (encode b) i C := by
    calc
      _ = ∑ i, ∑ _C ∈ L.matching i, 2 * L.epsilon * N := by
        simp only [sum_const, nsmul_eq_mul]
        rw [← sum_mul, hCounts.1, mul_comm m]
      _ ≤ ∑ i, ∑ C ∈ L.matching i, ∑ b, term b (encode b) i C :=
        sum_le_sum fun i _ => sum_le_sum fun C hC => hEdge i C hC
      _ = ∑ i, ∑ b, ∑ C ∈ L.matching i, term b (encode b) i C :=
        sum_congr rfl (fun i _ => sum_comm)
      _ = _ := sum_comm
  have hAverage : 2 * L.epsilon ≤ avg fun b => L.xorVal fun i => sgn (b i) := by
    unfold avg
    apply (le_div_iff₀ hN).2
    calc
      _ ≤ (∑ b, ∑ i, ∑ C ∈ L.matching i, term b (encode b) i C) / m :=
        (le_div_iff₀ hm').2 hTotal
      _ = ∑ b, L.xorPoly (fun i => sgn (b i)) (encode b) := by
        rw [sum_div]
        exact sum_congr rfl (fun b _ => (hPoly b (encode b)).symm)
      _ ≤ _ := sum_le_sum fun b _ => hMax b
  exact hAverage

/-- **Hypergraph decomposition** [AGKM23, Lemma 3.2 and Algorithm 3.5]: there are sub-hypergraphs `H'ᵢ ⊆ Hᵢ`
whose union has every pair degree at most `d`, and every removed hyperedge contains a pair
that is heavy (degree `> d`) in the original union. A removed hyperedge `C ⊇ p` is the edge
`(C \ p, p)` of the bipartite graph `Gᵢ`, so this encodes the paper's correspondence between
removed hyperedges and edges of `Gᵢ`.

**Proof sketch.** Keep the edges that contain no pair heavy in the original union. Each removed
edge therefore contains a heavy pair. Every originally heavy pair has degree zero in the
remaining union. The degree of every other pair can only decrease, so it remains at most `d`. -/
theorem hypergraph_decomposition {k n : ℕ} (L : NormalLDC k n) (d : ℕ) (hd : 0 < d) :
    ∃ H' : Fin k → Hypergraph n,
      (∀ i, H' i ⊆ L.matching i) ∧
      Hypergraph.pairDegreeBound (univ.biUnion H') d ∧
      ∀ i, ∀ C ∈ L.matching i \ H' i, ∃ p ∈ heavyPairs n L.combined d, p ⊆ C := by
  classical
  let H' (i : Fin k) := (L.matching i).filter fun C =>
    ¬ ∃ p ∈ heavyPairs n L.combined d, p ⊆ C
  have hSub (i : Fin k) : H' i ⊆ L.matching i := by
    exact filter_subset _ _
  have hHeavy (u v : Fin n) (huv : u ≠ v) :
      ({u, v} : Finset (Fin n)) ∈ heavyPairs n L.combined d ↔
        d < L.combined.degree {u, v} := by
    have hPair : ({u, v} : Finset (Fin n)) ∈
        (univ.product univ).image (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n))) :=
      mem_image.mpr ⟨(u, v), mem_product.mpr ⟨mem_univ _, mem_univ _⟩, rfl⟩
    constructor
    · intro h
      exact (mem_filter.mp h).2.2
    · intro h
      exact mem_filter.mpr ⟨hPair, card_pair huv, h⟩
  have hBound : Hypergraph.pairDegreeBound (univ.biUnion H') d := by
    intro u v huv
    let p : Finset (Fin n) := {u, v}
    let containing := (univ.biUnion H').filter fun C => p ⊆ C
    change containing.card ≤ d
    by_cases h : d < L.combined.degree p
    · have hp : p ∈ heavyPairs n L.combined d := (hHeavy u v huv).mpr h
      have hEmpty : containing = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro C hC
        obtain ⟨hUnion, hPC⟩ := mem_filter.mp hC
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hUnion
        exact (mem_filter.mp hi).2 ⟨p, hp, hPC⟩
      rw [hEmpty, card_empty]
      exact Nat.le_of_lt hd
    · have hUnion : univ.biUnion H' ⊆ L.combined := by
        intro C hC
        obtain ⟨i, hi, hEdge⟩ := mem_biUnion.mp hC
        exact mem_biUnion.mpr ⟨i, hi, hSub i hEdge⟩
      have hDegree : containing.card ≤ L.combined.degree p := by
        exact card_le_card (filter_subset_filter (fun C => p ⊆ C) hUnion)
      exact hDegree.trans (Nat.le_of_not_gt h)
  have hRemoved (i : Fin k) (C : Finset (Fin n)) (hC : C ∈ L.matching i \ H' i) :
      ∃ p ∈ heavyPairs n L.combined d, p ⊆ C := by
    by_contra h
    obtain ⟨hIn, hOut⟩ := mem_sdiff.mp hC
    exact hOut (mem_filter.mpr ⟨hIn, h⟩)
  exact ⟨H', hSub, hBound, hRemoved⟩

/-- A bipartite graph between `Fin n` and `Fin p` is a matching when no two edges share an
endpoint. -/
def IsBipartiteMatching {n p : ℕ} (G : Finset (Fin n × Fin p)) : Prop :=
  ∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2

/-- The 2-XOR polynomial `g_b(x, y) = ∑ᵢ bᵢ ∑_{(v,p) ∈ Gᵢ} x_v y_p` [AGKM23, §3]. -/
def twoXorPoly {k n p : ℕ} (G : Fin k → Finset (Fin n × Fin p))
    (b : Fin k → Bool) (x : Fin n → Bool) (y : Fin p → Bool) : ℝ :=
  ∑ i, (sgn (b i) : ℝ) * ∑ e ∈ G i, ((sgn (x e.1) * sgn (y e.2) : ℤ) : ℝ)

/-- `val(g_b)`, the maximum of `g_b` over all `±1` assignments `x`, `y`. -/
def twoXorVal {k n p : ℕ} (G : Fin k → Finset (Fin n × Fin p)) (b : Fin k → Bool) : ℝ :=
  univ.sup' univ_nonempty fun xy : (Fin n → Bool) × (Fin p → Bool) => twoXorPoly G b xy.1 xy.2

/-- The spectral norm `‖M‖₂` of a real matrix: the operator norm of `M` acting on Euclidean
space. -/
def specNorm {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p] (M : Matrix m p ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

/-- **Matrix Khintchine, Rademacher series** [AGKM23, Fact 2.5] [Tro15, Thm. 4.1.1]: for fixed real `d₁ × d₂`
matrices `B₁, …, B_k` and uniform random signs, `𝔼‖∑ bᵢ Bᵢ‖ ≤ √(2 v log(d₁ + d₂))`, where
`v = max(‖∑ Bᵢ Bᵢᵀ‖, ‖∑ Bᵢᵀ Bᵢ‖)`. An external result, so it is a named hypothesis for
downstream theorems rather than a theorem here. -/
def MatrixKhintchine : Prop :=
  ∀ (k d₁ d₂ : ℕ) (B : Fin k → Matrix (Fin d₁) (Fin d₂) ℝ),
    (avg fun b => specNorm (∑ i, (sgn (b i) : ℝ) • B i)) ≤
      Real.sqrt (2 * max (specNorm (∑ i, B i * Matrix.transpose (B i)))
        (specNorm (∑ i, Matrix.transpose (B i) * B i)) * Real.log ((d₁ + d₂ : ℕ) : ℝ))

/-- **2-XOR refutation** [AGKM23, Lemma 3.3]: there is one absolute constant `C` such that for
bipartite matchings `G₁, …, G_k` from `[n]` to `P` with `|P| ≤ nk/d`,
`𝔼_b[val(g_b)] ≤ C · n · k · √(log n / d)`.

**Deviation:** The paper uses Fact 2.5 (Matrix Khintchine), which is taken here as a named
hypothesis. -/
theorem two_xor_refutation (hK : MatrixKhintchine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n d p : ℕ) (G : Fin k → Finset (Fin n × Fin p)),
      2 ≤ n → 0 < d → (∀ i, IsBipartiteMatching (G i)) → p * d ≤ n * k →
      avg (fun b => twoXorVal G b) ≤ C * n * k * Real.sqrt (Real.log n / d) := by
  sorry

/-- The unnormalized 3-XOR polynomial `f_b(x) = ∑ᵢ bᵢ ∑_{C ∈ Hᵢ} ∏_{v ∈ C} x_v`
[AGKM23, Lemma 3.4]. `NormalLDC.xorPoly` is the version divided by `m`. -/
def xorPolyRaw {k n : ℕ} (H : Fin k → Hypergraph n) (b : Fin k → Bool) (x : Fin n → Bool) : ℝ :=
  ∑ i, (sgn (b i) : ℝ) * ∑ C ∈ H i, ((∏ v ∈ C, sgn (x v) : ℤ) : ℝ)

/-- `val(f_b)`, the maximum of `f_b` over all `±1` assignments. -/
def xorValRaw {k n : ℕ} (H : Fin k → Hypergraph n) (b : Fin k → Bool) : ℝ :=
  univ.sup' univ_nonempty fun x : Fin n → Bool => xorPolyRaw H b x

/-- The derived 4-XOR polynomial [AGKM23, §4]. For `L ⊆ [k]` (given by `inL`) and `R` its
complement, `f_{L,R}(x) = ∑_{i ∈ L, j ∈ R} ∑_u ∑_{(u,C) ∈ Hᵢ, (u,C') ∈ Hⱼ} bᵢ bⱼ x_C x_{C'}`,
where `(u, C)` is the hyperedge `{u} ∪ C`. -/
def derivedPoly {k n : ℕ} (H : Fin k → Hypergraph n) (b : Fin k → Bool) (inL : Fin k → Bool)
    (x : Fin n → Bool) : ℝ :=
  ∑ i ∈ univ.filter (fun i => inL i = true), ∑ j ∈ univ.filter (fun j => inL j = false),
    ∑ e ∈ H i, ∑ e' ∈ H j, ∑ u ∈ e ∩ e',
      ((sgn (b i) * sgn (b j) * (∏ v ∈ e.erase u, sgn (x v)) * ∏ v ∈ e'.erase u, sgn (x v) : ℤ) : ℝ)

/-- `val(f_{L,R})`, the maximum of `f_{L,R}` over all `±1` assignments. -/
def derivedVal {k n : ℕ} (H : Fin k → Hypergraph n) (b : Fin k → Bool) (inL : Fin k → Bool) :
    ℝ :=
  univ.sup' univ_nonempty fun x : Fin n → Bool => derivedPoly H b inL x

/-- For distinct indices, one quarter of the Boolean partitions put the first in the left
part and the second in the right part [AGKM23, Lemma 4.1]. Equal indices contribute zero.

**Proof sketch.** Flipping either of the two distinct coordinates permutes the partitions.
Exactly one of the four choices of flips places the indices on the specified sides. Summing
over partitions therefore gives four copies of the weighted count. -/
private theorem sum_cut_weights {k : ℕ} (i j : Fin k) (r : ℝ) :
    4 * (∑ p : Fin k → Bool, if p i = true ∧ p j = false then r else 0) =
      (2 : ℝ) ^ k * (if i = j then 0 else r) := by
  classical
  by_cases hij : i = j
  · subst j
    have hFalse (p : Fin k → Bool) : ¬ (p i = true ∧ p i = false) := by
      cases p i <;> simp
    simp [hFalse]
  · let f (p : Fin k → Bool) := if p i = true ∧ p j = false then r else 0
    let flip (a : Fin k) (p : Fin k → Bool) (t : Fin k) :=
      if t = a then !(p t) else p t
    have hInv (a : Fin k) (p : Fin k → Bool) : flip a (flip a p) = p := by
      funext t
      by_cases h : t = a <;> simp [flip, h]
    let perm (a : Fin k) : Equiv.Perm (Fin k → Bool) :=
      ⟨flip a, flip a, hInv a, hInv a⟩
    have hi : (∑ p, f (flip i p)) = ∑ p, f p := Equiv.sum_comp (perm i) f
    have hj : (∑ p, f (flip j p)) = ∑ p, f p := Equiv.sum_comp (perm j) f
    have hBoth : (∑ p, f (flip i (flip j p))) = ∑ p, f p :=
      (Equiv.sum_comp (perm j) (fun p => f (flip i p))).trans hi
    have hFour (p : Fin k → Bool) :
        f p + f (flip i p) + f (flip j p) + f (flip i (flip j p)) = r := by
      cases hp : p i <;> cases hq : p j <;> simp [f, flip, hp, hq, hij, Ne.symm hij]
    have hSum := sum_congr (s₁ := (univ : Finset (Fin k → Bool))) rfl (fun p _ => hFour p)
    simp only [sum_add_distrib, hi, hj, hBoth] at hSum
    have hCount : (∑ _p : Fin k → Bool, r) = (2 : ℝ) ^ k * r := by simp
    change 4 * (∑ p, f p) = _
    rw [if_neg hij, ← hCount]
    linarith only [hSum]

/-- **Cauchy–Schwarz trick** [AGKM23, Lemma 4.1]: for 3-uniform matchings with `m` hyperedges
in total, `9 · val(f)² ≤ 3nm + 4n · 𝔼_{(L,R)} val(f_{L,R})`, where each index lies in `L`
independently with probability `1/2`.

**Proof sketch.** Fix an assignment attaining the maximum. Sum the signed edge contributions
at each vertex, counting each edge at its three vertices. Cauchy–Schwarz bounds the square
of this sum by `n` times the sum of the squared vertex totals. In each matching a vertex
meets at most one edge, so the diagonal terms count exactly the `3m` incidences. Each ordered
off-diagonal pair lies across the directed cut with probability `1/4`. Its two edges share
the vertex sign, which cancels, leaving the corresponding term of the derived polynomial.
Replace each derived evaluation by its maximum to obtain the bound. -/
theorem cauchy_schwarz_trick {k n : ℕ} (H : Fin k → Hypergraph n)
    (huni : ∀ i, (H i).IsUniform 3) (hmatch : ∀ i, (H i).IsMatching) (b : Fin k → Bool) :
    9 * xorValRaw H b ^ 2 ≤
      3 * n * ((∑ i, (H i).card : ℕ) : ℝ) + 4 * n * avg (fun inL => derivedVal H b inL) := by
  classical
  let m : ℝ := ((∑ i, (H i).card : ℕ) : ℝ)
  let N : ℝ := (2 : ℝ) ^ k
  obtain ⟨x, _, hx⟩ := exists_mem_eq_sup' univ_nonempty (xorPolyRaw H b)
  change xorValRaw H b = xorPolyRaw H b x at hx
  let sign (v : Fin n) : ℝ := sgn (x v)
  let weight (i : Fin k) (e : Finset (Fin n)) := (sgn (b i) : ℝ) * ∏ v ∈ e, sign v
  let incident (u : Fin n) (i : Fin k) := (H i).filter (u ∈ ·)
  let a (u : Fin n) (i : Fin k) := ∑ e ∈ incident u i, weight i e
  let offDiag (u : Fin n) (i j : Fin k) := if i = j then 0 else a u i * a u j
  have hSign (bit : Bool) : (sgn bit : ℝ) ^ 2 = 1 := by
    cases bit <;> norm_num [sgn]
  -- Summing at the vertices counts every edge three times.
  have hIncidence (w : Fin k → Finset (Fin n) → ℝ) :
      (∑ u, ∑ i, ∑ e ∈ incident u i, w i e) = 3 * ∑ i, ∑ e ∈ H i, w i e := by
    calc
      _ = ∑ i, ∑ u, ∑ e ∈ incident u i, w i e := sum_comm
      _ = ∑ i, ∑ e ∈ H i, ∑ _u ∈ e, w i e := by
        refine sum_congr rfl fun i _ => ?_
        simp only [incident, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_filter]
        have hFilter : (univ : Finset (Fin n)).filter (· ∈ e) = e := by
          ext u
          simp
        rw [hFilter]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun e he => ?_
        simp [huni i e he, nsmul_eq_mul]
  have hRaw : (∑ u, ∑ i, a u i) = 3 * xorPolyRaw H b x := by
    simpa only [a, xorPolyRaw, weight, sign, Int.cast_prod, mul_sum] using hIncidence weight
  -- The matching condition reduces each squared contribution to an incidence count.
  have hDiagonal : (∑ u, ∑ i, a u i ^ 2) = 3 * m := by
    have hLocal (u : Fin n) (i : Fin k) : a u i ^ 2 = ∑ e ∈ incident u i, (1 : ℝ) := by
      by_cases h : (incident u i).Nonempty
      · obtain ⟨e, he⟩ := h
        have hSingleton : incident u i = {e} := by
          refine eq_singleton_iff_unique_mem.mpr ⟨he, ?_⟩
          intro e' he'
          obtain ⟨heH, hue⟩ := mem_filter.mp he
          obtain ⟨he'H, hue'⟩ := mem_filter.mp he'
          by_contra hne
          exact disjoint_left.mp (hmatch i e' he'H e heH hne) hue' hue
        have hWeight : weight i e ^ 2 = 1 := by
          dsimp only [weight]
          rw [mul_pow, hSign, one_mul, ← prod_pow]
          exact prod_eq_one fun v _ => hSign (x v)
        simpa only [a, hSingleton, sum_singleton] using hWeight
      · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp h
        simp [a, hEmpty]
    simp_rw [hLocal]
    rw [hIncidence]
    simp [m, Nat.cast_sum]
  have hPair (i j : Fin k) :
      (∑ u, a u i * a u j) =
        ∑ e ∈ H i, ∑ e' ∈ H j, ∑ u ∈ e ∩ e', weight i e * weight j e' := by
    let w (u : Fin n) (e e' : Finset (Fin n)) :=
      if u ∈ e ∩ e' then weight i e * weight j e' else 0
    calc
      _ = ∑ u, ∑ e ∈ H i, ∑ e' ∈ H j, w u e e' := by
        apply sum_congr rfl
        intro u _
        simp only [a, incident, sum_filter, sum_mul_sum]
        refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_
        by_cases he : u ∈ e <;> by_cases he' : u ∈ e' <;> simp [w, mem_inter, he, he']
      _ = ∑ e ∈ H i, ∑ u, ∑ e' ∈ H j, w u e e' := sum_comm
      _ = ∑ e ∈ H i, ∑ e' ∈ H j, ∑ u, w u e e' :=
        sum_congr rfl fun e _ => sum_comm
      _ = _ := by
        refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_
        dsimp only [w]
        rw [← sum_filter]
        have hFilter : (univ : Finset (Fin n)).filter (· ∈ e ∩ e') = e ∩ e' := by
          ext u
          simp
        rw [hFilter]
  -- A pair across the cut contributes the product of the clauses with their shared vertex erased.
  have hDerived (p : Fin k → Bool) :
      derivedPoly H b p x = ∑ u, ∑ i, ∑ j,
        if p i = true ∧ p j = false then a u i * a u j else 0 := by
    let L := univ.filter (fun i => p i = true)
    let R := univ.filter (fun j => p j = false)
    have hCut : derivedPoly H b p x = ∑ i ∈ L, ∑ j ∈ R, ∑ u, a u i * a u j := by
      unfold derivedPoly
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hPair]
      refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => sum_congr rfl fun u hu => ?_
      simp only [weight, Int.cast_mul, Int.cast_prod]
      change (sgn (b i) : ℝ) * (sgn (b j) : ℝ) *
          (∏ v ∈ e.erase u, sign v) * (∏ v ∈ e'.erase u, sign v) =
        ((sgn (b i) : ℝ) * ∏ v ∈ e, sign v) * ((sgn (b j) : ℝ) * ∏ v ∈ e', sign v)
      rw [← mul_prod_erase e sign (mem_inter.mp hu).1, ← mul_prod_erase e' sign (mem_inter.mp hu).2]
      have huSign : sign u * sign u = 1 := by
        rw [← pow_two]
        exact hSign (x u)
      symm
      calc
        _ = (sgn (b i) : ℝ) * (sgn (b j) : ℝ) *
            (∏ v ∈ e.erase u, sign v) * (∏ v ∈ e'.erase u, sign v) *
            (sign u * sign u) := by ring
        _ = _ := by rw [huSign, mul_one]
    calc
      _ = ∑ i ∈ L, ∑ j ∈ R, ∑ u, a u i * a u j := hCut
      _ = ∑ i ∈ L, ∑ u, ∑ j ∈ R, a u i * a u j :=
        sum_congr rfl fun i _ => sum_comm
      _ = ∑ u, ∑ i ∈ L, ∑ j ∈ R, a u i * a u j := sum_comm
      _ = _ := by
        refine sum_congr rfl fun u _ => ?_
        simp only [L, R, sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : p i = true <;> simp [hi]
  have hMean : 4 * avg (fun p => derivedPoly H b p x) = ∑ u, ∑ i, ∑ j, offDiag u i j := by
    let w (u : Fin n) (i j : Fin k) (p : Fin k → Bool) :=
      if p i = true ∧ p j = false then a u i * a u j else 0
    have hSwap : (∑ p, derivedPoly H b p x) = ∑ u, ∑ i, ∑ j, ∑ p, w u i j p := by
      calc
        _ = ∑ p, ∑ u, ∑ i, ∑ j, w u i j p := sum_congr rfl fun p _ => hDerived p
        _ = ∑ u, ∑ p, ∑ i, ∑ j, w u i j p := sum_comm
        _ = ∑ u, ∑ i, ∑ p, ∑ j, w u i j p := sum_congr rfl fun u _ => sum_comm
        _ = _ := sum_congr rfl fun u _ => sum_congr rfl fun i _ => sum_comm
    have hN : 0 < N := by
      dsimp [N]
      positivity
    unfold avg
    rw [hSwap, ← mul_div_assoc]
    apply (div_eq_iff (ne_of_gt hN)).2
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← mul_sum]
    exact (sum_cut_weights i j (a u i * a u j)).trans (mul_comm N (offDiag u i j))
  have hSquare : (∑ u, (∑ i, a u i) ^ 2) = 3 * m + 4 * avg (fun p => derivedPoly H b p x) := by
    have hSplit (u : Fin n) (i : Fin k) :
        (∑ j, a u i * a u j) = a u i ^ 2 + ∑ j, offDiag u i j := by
      calc
        _ = ∑ j, ((if i = j then a u i ^ 2 else 0) + offDiag u i j) := by
          refine sum_congr rfl fun j _ => ?_
          by_cases h : i = j
          · subst j
            simp [offDiag, pow_two]
          · simp [offDiag, h]
        _ = _ := by simp [sum_add_distrib]
    calc
      _ = ∑ u, ((∑ i, a u i ^ 2) + ∑ i, ∑ j, offDiag u i j) := by
        refine sum_congr rfl fun u _ => ?_
        rw [pow_two, sum_mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => hSplit u i
      _ = _ := by rw [sum_add_distrib, hDiagonal, ← hMean]
  -- Apply Cauchy–Schwarz and compare every derived evaluation with its maximum.
  have hBound : 9 * xorPolyRaw H b x ^ 2 ≤
      3 * n * m + 4 * n * avg (fun p => derivedVal H b p) := by
    have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1 : ℝ))
      (fun u => ∑ i, a u i)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]
      at hCS
    rw [hRaw, hSquare] at hCS
    have hMax : avg (fun p => derivedPoly H b p x) ≤ avg (fun p => derivedVal H b p) := by
      unfold avg
      refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
      intro p _
      exact le_sup' (derivedPoly H b p) (mem_univ x)
    calc
      _ = (3 * xorPolyRaw H b x) ^ 2 := by ring
      _ ≤ (n : ℝ) * (3 * m + 4 * avg (fun p => derivedPoly H b p x)) := hCS
      _ ≤ (n : ℝ) * (3 * m + 4 * avg (fun p => derivedVal H b p)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left hMax (by norm_num)) _) (Nat.cast_nonneg _)
      _ = _ := by ring
  rw [hx]
  exact hBound

/-- The relation `S ↔^{C,C'} T` [AGKM23, Def. 4.4]: `S ⊕ T = C⁽¹⁾ ⊕ C'⁽²⁾`, and each of `S`
and `T` meets each of `C⁽¹⁾` and `C'⁽²⁾` in exactly one element. -/
def Linked {n : ℕ} (C C' : Finset (Fin n)) (S T : Finset (DoubleCopy n)) : Prop :=
  symmDiff S T = symmDiff (liftCopy1 C) (liftCopy2 C') ∧
    (S ∩ liftCopy1 C).card = 1 ∧ (S ∩ liftCopy2 C').card = 1 ∧
    (T ∩ liftCopy1 C).card = 1 ∧ (T ∩ liftCopy2 C').card = 1

open Classical in
/-- **Linked-pair count** [AGKM23, §4.2, proof of Lemma 4.7]: for pairs `C`, `C'` and level
`ℓ ≥ 2`, there are exactly `4 · C(2n-4, ℓ-2)` pairs `(S, T)` of `ℓ`-subsets of `[n] × [2]`
with `S ↔^{C,C'} T`. **Deviation:** this is the count before half-clause pruning; Lemma 4.7's
lower bound `2 · C(2n-4, ℓ-2)` for the pruned matrix needs [AGKM23, Defs. 4.3, 4.8], which are
not formalized yet.

**Proof sketch.** The two lifted pairs lie in disjoint copies. A valid first set chooses
one element from each lifted pair and an `(ℓ − 2)`-subset of their complement. Taking the
symmetric difference with the union of the lifted pairs forces the second set. It swaps the
chosen element in each pair and preserves the rest of the set, so the second set also has
size `ℓ` and meets each lifted pair once. This gives a bijection with the three independent
choices, whose cardinalities multiply to `4 · C(2n-4, ℓ-2)`. -/
theorem linked_pair_count {n ℓ : ℕ} (C C' : Finset (Fin n)) (hC : C.card = 2)
    (hC' : C'.card = 2) (hℓ : 2 ≤ ℓ) :
    ((univ : Finset (Finset (DoubleCopy n) × Finset (DoubleCopy n))).filter
        fun ST => ST.1.card = ℓ ∧ ST.2.card = ℓ ∧ Linked C C' ST.1 ST.2).card =
      4 * (2 * n - 4).choose (ℓ - 2) := by
  let A := liftCopy1 C
  let B := liftCopy2 C'
  let X := A ∪ B
  let U := (univ : Finset (DoubleCopy n)) \ X
  let valid := (univ : Finset (Finset (DoubleCopy n))).filter fun S =>
    S.card = ℓ ∧ (S ∩ A).card = 1 ∧ (S ∩ B).card = 1
  let choices := (A.powersetCard 1 ×ˢ B.powersetCard 1) ×ˢ U.powersetCard (ℓ - 2)
  -- The lifted pairs are disjoint and partition any set together with the outside part.
  have hDisjoint : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxA hxB
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hxA
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hxB
    have h : (0 : Fin 2) = 1 := congrArg Prod.snd (ha.trans hb.symm)
    exact (by decide : (0 : Fin 2) ≠ 1) h
  have hSizes : A.card = 2 ∧ B.card = 2 ∧ U.card = 2 * n - 4 := by
    have hA : A.card = 2 := (card_map _).trans hC
    have hB : B.card = 2 := (card_map _).trans hC'
    refine ⟨hA, hB, ?_⟩
    change ((univ : Finset (DoubleCopy n)) \ X).card = _
    rw [card_sdiff_of_subset (subset_univ _)]
    change (univ : Finset (DoubleCopy n)).card - (A ∪ B).card = _
    rw [card_union_of_disjoint hDisjoint, hA, hB]
    simp [Fintype.card_prod, Nat.mul_comm]
  have hPartition (S : Finset (DoubleCopy n)) :
      (S ∩ A).card + (S ∩ B).card + (S \ X).card = S.card := by
    have hParts : Disjoint (S ∩ A) (S ∩ B) :=
      hDisjoint.mono inter_subset_right inter_subset_right
    have hInter : (S ∩ X).card = (S ∩ A).card + (S ∩ B).card := by
      change (S ∩ (A ∪ B)).card = _
      rw [inter_union_distrib_left, card_union_of_disjoint hParts]
    rw [← hInter, card_inter_add_card_sdiff]
  -- Flipping the lifted pairs preserves their intersection sizes and the outside part.
  have hFlip (S : Finset (DoubleCopy n)) (hA : (S ∩ A).card = 1)
      (hB : (S ∩ B).card = 1) :
      (symmDiff S X).card = S.card ∧
        (symmDiff S X ∩ A).card = 1 ∧ (symmDiff S X ∩ B).card = 1 := by
    have hSwap (P : Finset (DoubleCopy n)) (hPX : P ⊆ X)
        (hP : P.card = 2) (hSP : (S ∩ P).card = 1) :
        (symmDiff S X ∩ P).card = 1 := by
      have hSet : symmDiff S X ∩ P = P \ S := by
        ext x
        simp only [mem_inter, mem_symmDiff, mem_sdiff]
        by_cases hx : x ∈ P
        · simp [hx, hPX hx]
        · simp [hx]
      rw [hSet, card_sdiff, hP, hSP]
    have hA' := hSwap A subset_union_left hSizes.1 hA
    have hB' := hSwap B subset_union_right hSizes.2.1 hB
    refine ⟨?_, hA', hB'⟩
    have hS := hPartition S
    have hT := hPartition (symmDiff S X)
    rw [hA, hB] at hS
    rw [hA', hB', symmDiff_sdiff_right] at hT
    exact hT.symm.trans hS
  -- The symmetric-difference equation determines the second set from the first.
  have hPairs :
      (univ.filter fun ST : Finset (DoubleCopy n) × Finset (DoubleCopy n) =>
        ST.1.card = ℓ ∧ ST.2.card = ℓ ∧ Linked C C' ST.1 ST.2) =
        valid.image (fun S => (S, symmDiff S X)) := by
    have hX : symmDiff A B = X := symmDiff_eq_union hDisjoint
    ext ST
    rcases ST with ⟨S, T⟩
    simp only [valid, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hS, _, hDiff, hA, hB, _, _⟩
      change symmDiff S T = symmDiff A B at hDiff
      have hT : symmDiff S X = T := by
        rw [← hX, ← hDiff, symmDiff_symmDiff_cancel_left]
      exact ⟨S, ⟨hS, hA, hB⟩, congrArg (Prod.mk S) hT⟩
    · rintro ⟨W, ⟨hW, hA, hB⟩, hPair⟩
      cases hPair
      obtain ⟨hT, hA', hB'⟩ := hFlip S hA hB
      refine ⟨hW, hT.trans hW, ?_, hA, hB, hA', hB'⟩
      change symmDiff S (symmDiff S X) = symmDiff A B
      rw [symmDiff_symmDiff_cancel_left, hX]
  -- Splitting a valid first set and reassembling the three choices are inverse maps.
  have hChoices : valid.card = choices.card := by
    let split (S : Finset (DoubleCopy n)) := ((S ∩ A, S ∩ B), S \ X)
    let assemble (p : (Finset (DoubleCopy n) × Finset (DoubleCopy n)) ×
        Finset (DoubleCopy n)) := p.1.1 ∪ p.1.2 ∪ p.2
    have hRecover (p) (hp : p ∈ choices) : split (assemble p) = p := by
      rcases p with ⟨⟨P, Q⟩, R⟩
      simp only [choices, mem_product, mem_powersetCard] at hp
      obtain ⟨⟨⟨hP, _⟩, ⟨hQ, _⟩⟩, hR, _⟩ := hp
      simp only [split, assemble, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      all_goals
        ext x
        have hxP : x ∈ P → x ∈ A := fun hx => hP hx
        have hxQ : x ∈ Q → x ∈ B := fun hx => hQ hx
        have hxR : x ∈ R → x ∉ A ∧ x ∉ B := by
          intro hx
          have hn := (mem_sdiff.mp (hR hx)).2
          simpa only [X, mem_union, not_or] using hn
        have hxAB : x ∈ A → x ∉ B := fun hx => disjoint_left.mp hDisjoint hx
        simp only [X, mem_inter, mem_union, mem_sdiff]
        tauto
    refine card_nbij' split assemble ?_ ?_ ?_ (fun p hp => hRecover p hp)
    · intro S hS
      change split S ∈ choices
      obtain ⟨_, hCard, hA, hB⟩ := mem_filter.mp hS
      have hOutside := hPartition S
      simp only [choices, split, mem_product, mem_powersetCard]
      refine ⟨⟨⟨inter_subset_right, hA⟩, ⟨inter_subset_right, hB⟩⟩, ?_, ?_⟩
      · exact sdiff_subset_sdiff (subset_univ _) (Subset.rfl)
      · omega
    · intro p hp
      change p ∈ choices at hp
      have hParts := hRecover p hp
      have hSizesP := hp
      simp only [choices, mem_product, mem_powersetCard] at hSizesP
      obtain ⟨⟨⟨_, hP⟩, ⟨_, hQ⟩⟩, _, hR⟩ := hSizesP
      have hA := congrArg (fun q => q.1.1.card) hParts
      have hB := congrArg (fun q => q.1.2.card) hParts
      have hU := congrArg (fun q => q.2.card) hParts
      change ((assemble p) ∩ A).card = p.1.1.card at hA
      change ((assemble p) ∩ B).card = p.1.2.card at hB
      change ((assemble p) \ X).card = p.2.card at hU
      rw [hP] at hA
      rw [hQ] at hB
      rw [hR] at hU
      have hTotal := hPartition (assemble p)
      exact mem_filter.mpr ⟨mem_univ _, by omega, hA, hB⟩
    · intro S _
      ext x
      simp only [assemble, split, X, mem_inter, mem_union, mem_sdiff]
      tauto
  have hCount : choices.card = 4 * (2 * n - 4).choose (ℓ - 2) := by
    simp only [choices, card_product, card_powersetCard, Nat.choose_one_right,
      hSizes.1, hSizes.2.1, hSizes.2.2]
  rw [hPairs, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hChoices, hCount]

/-- The `ℓ`-subsets of `[n] × [2]`, which index the Kikuchi matrices [AGKM23, Def. 4.4]. -/
abbrev LevelSet (n ℓ : ℕ) : Type := {S : Finset (DoubleCopy n) // S.card = ℓ}

/-- The half clauses `P_{i,j}` [AGKM23, Def. 4.3]: the pairs `{v⁽¹⁾, w⁽²⁾}` such that some
`(u, C) ∈ Hᵢ` and `(u, C') ∈ Hⱼ` have `v ∈ C` and `w ∈ C'`. -/
def halfClausesPair {k n : ℕ} (H : Fin k → Hypergraph n) (i j : Fin k) :
    Finset (Finset (DoubleCopy n)) :=
  (H i).biUnion fun e => (H j).biUnion fun e' => (e ∩ e').biUnion fun u =>
    (e.erase u).biUnion fun v => (e'.erase u).image fun w =>
      ({copy1 v, copy2 w} : Finset (DoubleCopy n))

/-- The half clauses `Pᵢ = ⋃_{j ∈ R} P_{i,j}` [AGKM23, Def. 4.3], where `R` is the set of
indices with `inL j = false`. -/
def halfClauses {k n : ℕ} (H : Fin k → Hypergraph n) (inL : Fin k → Bool) (i : Fin k) :
    Finset (Finset (DoubleCopy n)) :=
  (univ.filter fun j => inL j = false).biUnion fun j => halfClausesPair H i j

open Classical in
/-- The `0/1` matrix `B^{(i,C,C')}` [AGKM23, Def. 4.4]: entry `(S, T)` is `1` when
`S ↔^{C,C'} T` and each of `S` and `T` contains at most one half clause from `Pᵢ`. -/
def kikuchiBlock {k n ℓ : ℕ} (H : Fin k → Hypergraph n) (inL : Fin k → Bool) (i : Fin k)
    (C C' : Finset (Fin n)) : Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ :=
  Matrix.of fun S T => if Linked C C' S.1 T.1 ∧ ((halfClauses H inL i).filter (· ⊆ S.1)).card ≤ 1 ∧
      ((halfClauses H inL i).filter (· ⊆ T.1)).card ≤ 1 then 1 else 0

/-- The sum `∑_u ∑_{(u,C) ∈ Hᵢ, (u,C') ∈ Hⱼ} M(C, C')` over pairs of hyperedges of `Hᵢ` and `Hⱼ`
that share a vertex `u`, where `(u, C)` is the hyperedge `{u} ∪ C` [AGKM23, Def. 4.4]. -/
def sumShared {k n : ℕ} {X : Type*} [AddCommMonoid X] (H : Fin k → Hypergraph n) (i j : Fin k)
    (M : Finset (Fin n) → Finset (Fin n) → X) : X :=
  ∑ e ∈ H i, ∑ e' ∈ H j, ∑ u ∈ e ∩ e', M (e.erase u) (e'.erase u)

/-- The matrix `Bᵢ = ∑_{j ∈ R} bⱼ B_{i,j}`, with `B_{i,j} = ∑ B^{(i,C,C')}` over shared-vertex
pairs [AGKM23, Def. 4.4]. -/
def kikuchiRow {k n ℓ : ℕ} (H : Fin k → Hypergraph n) (inL b : Fin k → Bool) (i : Fin k) :
    Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ :=
  ∑ j ∈ univ.filter (fun j => inL j = false),
    (sgn (b j) : ℝ) • sumShared H i j (kikuchiBlock (ℓ := ℓ) H inL i)

open Classical in
/-- **Row and column bound** [AGKM23, Lemma 4.6]: if every pair of vertices lies in at most `d`
hyperedges of `⋃ Hᵢ`, then for `i ∈ L` every row and every column of `Bᵢ` has at most `2d`
nonzero entries.

**Proof sketch.** A nonzero row entry supplies a half clause contained in the row index.
The block condition allows at most one such half clause, so every contributing block uses
the same two vertices. Its first vertex determines an edge of the matching at index `i`.
That edge gives at most two choices for the shared vertex. For each choice, the shared vertex
and the second half-clause vertex lie together in at most `d` edges of the union. The two edges
and the shared vertex determine the column by symmetric difference. This bounds the row count
by `2d`, and symmetry gives the column count. -/
theorem row_bound_le_two_d {k n ℓ d : ℕ} (H : Fin k → Hypergraph n)
    (huni : ∀ i, (H i).IsUniform 3) (hmatch : ∀ i, (H i).IsMatching)
    (hdeg : Hypergraph.pairDegreeBound (univ.biUnion H) d)
    (inL b : Fin k → Bool) (i : Fin k) (hi : inL i = true) (S : LevelSet n ℓ) :
    (univ.filter fun T => kikuchiRow (ℓ := ℓ) H inL b i S T ≠ 0).card ≤ 2 * d ∧
      (univ.filter fun T => kikuchiRow (ℓ := ℓ) H inL b i T S ≠ 0).card ≤ 2 * d := by
  classical
  let support := (univ : Finset (LevelSet n ℓ)).filter fun T =>
    kikuchiRow H inL b i S T ≠ 0
  let halves := (halfClauses H inL i).filter (· ⊆ S.1)
  have hBlockSym (C C' : Finset (Fin n)) (T : LevelSet n ℓ) :
      kikuchiBlock H inL i C C' S T = kikuchiBlock H inL i C C' T S := by
    have hLink : Linked C C' S.1 T.1 ↔ Linked C C' T.1 S.1 := by
      unfold Linked
      rw [symmDiff_comm S.1 T.1]
      tauto
    have hCondition :
        (Linked C C' S.1 T.1 ∧ halves.card ≤ 1 ∧
          ((halfClauses H inL i).filter (· ⊆ T.1)).card ≤ 1) ↔
        (Linked C C' T.1 S.1 ∧ ((halfClauses H inL i).filter (· ⊆ T.1)).card ≤ 1 ∧
          halves.card ≤ 1) := by
      rw [hLink]
      tauto
    simp only [kikuchiBlock, Matrix.of_apply]
    by_cases h : Linked C C' S.1 T.1 ∧ halves.card ≤ 1 ∧
        ((halfClauses H inL i).filter (· ⊆ T.1)).card ≤ 1
    · rw [if_pos h, if_pos (hCondition.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hCondition.mpr h'))]
  have hSymm (T : LevelSet n ℓ) :
      kikuchiRow H inL b i S T = kikuchiRow H inL b i T S := by
    simp only [kikuchiRow, sumShared, Matrix.sum_apply, Matrix.smul_apply, hBlockSym]
  -- Any nonzero entry has a contributing block whose two half-clause vertices lie in the row.
  have hNonzero (T : LevelSet n ℓ) (hT : T ∈ support) :
      ∃ j, inL j = false ∧ ∃ e ∈ H i, ∃ e' ∈ H j, ∃ u ∈ e ∩ e',
        Linked (e.erase u) (e'.erase u) S.1 T.1 ∧ halves.card ≤ 1 := by
    have h : kikuchiRow H inL b i S T ≠ 0 := (mem_filter.mp hT).2
    simp only [kikuchiRow, sumShared, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    obtain ⟨j, hj, hjNZ⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨e, he, heNZ⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hjNZ)
    obtain ⟨e', he', he'NZ⟩ := exists_ne_zero_of_sum_ne_zero heNZ
    obtain ⟨u, hu, huNZ⟩ := exists_ne_zero_of_sum_ne_zero he'NZ
    have hCondition : Linked (e.erase u) (e'.erase u) S.1 T.1 ∧
        halves.card ≤ 1 ∧ ((halfClauses H inL i).filter (· ⊆ T.1)).card ≤ 1 := by
      by_contra hFalse
      exact huNZ (if_neg hFalse)
    exact ⟨j, (mem_filter.mp hj).2, e, he, e', he', u, hu, hCondition.1, hCondition.2.1⟩
  have hWitness (T : LevelSet n ℓ) (hT : T ∈ support) :
      ∃ j, ∃ e ∈ H i, ∃ e' ∈ H j, ∃ u ∈ e ∩ e',
        ∃ v ∈ e.erase u, ∃ w ∈ e'.erase u,
          ({copy1 v, copy2 w} : Finset (DoubleCopy n)) ∈ halves ∧ halves.card ≤ 1 ∧
            Linked (e.erase u) (e'.erase u) S.1 T.1 := by
    obtain ⟨j, hj, e, he, e', he', u, hu, hLink, hSmall⟩ := hNonzero T hT
    have hLeft : (S.1 ∩ liftCopy1 (e.erase u)).Nonempty :=
      card_pos.mp (by rw [hLink.2.1]; decide)
    have hRight : (S.1 ∩ liftCopy2 (e'.erase u)).Nonempty :=
      card_pos.mp (by rw [hLink.2.2.1]; decide)
    obtain ⟨p, hp⟩ := hLeft
    obtain ⟨q, hq⟩ := hRight
    obtain ⟨v, hv, rfl⟩ := mem_map.mp (mem_inter.mp hp).2
    obtain ⟨w, hw, rfl⟩ := mem_map.mp (mem_inter.mp hq).2
    have hPair : ({copy1 v, copy2 w} : Finset (DoubleCopy n)) ∈ halfClausesPair H i j := by
      unfold halfClausesPair
      exact mem_biUnion.mpr ⟨e, he, mem_biUnion.mpr ⟨e', he',
        mem_biUnion.mpr ⟨u, hu, mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨w, hw, rfl⟩⟩⟩⟩⟩
    refine ⟨j, e, he, e', he', u, hu, v, hv, w, hw, mem_filter.mpr ⟨?_, ?_⟩, hSmall, hLink⟩
    · exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, hPair⟩
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (mem_inter.mp hp).1
      · exact (mem_inter.mp hq).1
  have hComponents (v w v' w' : Fin n)
      (h : ({copy1 v, copy2 w} : Finset (DoubleCopy n)) = {copy1 v', copy2 w'}) :
      v = v' ∧ w = w' := by
    have hCross (a b : Fin n) : copy1 a ≠ copy2 b := by
      intro heq
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd heq)
    have hLeft : copy1 v ∈ ({copy1 v', copy2 w'} : Finset (DoubleCopy n)) := by
      rw [← h]
      exact mem_insert_self _ _
    have hRight : copy2 w ∈ ({copy1 v', copy2 w'} : Finset (DoubleCopy n)) := by
      rw [← h]
      exact mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hLeft hRight
    exact ⟨congrArg Prod.fst (hLeft.resolve_right (hCross v w')),
      congrArg Prod.fst (hRight.resolve_left (hCross v' w).symm)⟩
  -- One half clause fixes the first edge. Count the remaining partners by pair degree.
  have hRow : support.card ≤ 2 * d := by
    by_cases hNonempty : support.Nonempty
    · obtain ⟨T, hT⟩ := hNonempty
      obtain ⟨j, e, he, e', he', u, hu, v, hv, w, hw, hHalf, hSmall, hLink⟩ := hWitness T hT
      let shared := (e.erase v).erase w
      let containing (a : Fin n) := (univ.biUnion H).filter fun E => ({a, w} : Finset _) ⊆ E
      let partner (a : Fin n) (E : Finset (Fin n)) :=
        symmDiff S.1 (symmDiff (liftCopy1 (e.erase a)) (liftCopy2 (E.erase a)))
      let columns := shared.biUnion fun a => (containing a).image (partner a)
      have hSubset : support.image Subtype.val ⊆ columns := by
        intro Q hQ
        obtain ⟨T', hT', rfl⟩ := mem_image.mp hQ
        obtain ⟨j', F, hF, F', hF', a, ha, v', hv', w', hw', hHalf', _, hLink'⟩ :=
          hWitness T' hT'
        obtain ⟨hvEq, hwEq⟩ :=
          hComponents v' w' v w (card_le_one_iff.mp hSmall hHalf' hHalf)
        subst v'
        subst w'
        have hEdge : F = e := by
          by_contra h
          exact disjoint_left.mp (hmatch i F hF e he h) (mem_of_mem_erase hv') (mem_of_mem_erase hv)
        subst F
        have hShared : a ∈ shared :=
          mem_erase.mpr ⟨(ne_of_mem_erase hw').symm,
            mem_erase.mpr ⟨(ne_of_mem_erase hv').symm, (mem_inter.mp ha).1⟩⟩
        have hContains : F' ∈ containing a := by
          refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j', mem_univ _, hF'⟩, ?_⟩
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact (mem_inter.mp ha).2
          · exact mem_of_mem_erase hw'
        have hPartner : partner a F' = T'.1 := by
          apply symmDiff_right_injective S.1
          change symmDiff S.1 (symmDiff S.1
            (symmDiff (liftCopy1 (e.erase a)) (liftCopy2 (F'.erase a)))) = symmDiff S.1 T'.1
          rw [symmDiff_symmDiff_cancel_left, hLink'.1]
        exact mem_biUnion.mpr ⟨a, hShared, mem_image.mpr ⟨F', hContains, hPartner⟩⟩
      have hSharedCard : shared.card ≤ 2 := by
        refine card_erase_le.trans ?_
        rw [card_erase_of_mem (mem_of_mem_erase hv), huni i e he]
      calc
        _ = (support.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ columns.card := card_le_card hSubset
        _ ≤ ∑ a ∈ shared, ((containing a).image (partner a)).card := card_biUnion_le
        _ ≤ ∑ _a ∈ shared, d :=
          sum_le_sum fun a ha => card_image_le.trans (hdeg a w (ne_of_mem_erase ha))
        _ = shared.card * d := by simp
        _ ≤ 2 * d := Nat.mul_le_mul_right _ hSharedCard
    · simp [Finset.not_nonempty_iff_eq_empty.mp hNonempty]
  have hColumn :
      (univ.filter fun T => kikuchiRow H inL b i T S ≠ 0) = support := by
    ext T
    simp only [support, mem_filter, hSymm T]
  exact ⟨hRow, hColumn ▸ hRow⟩

open Classical in
/-- `A` is a pruning of the Kikuchi blocks [AGKM23, Def. 4.8]: each `A^{(i,C,C')}` agrees with
`B^{(i,C,C')}` except that some entries are set to zero, and for every `i ∈ L`, `j ∈ R` and
`(u, C) ∈ Hᵢ`, `(u, C') ∈ Hⱼ` exactly `D = 2 · C(2n-4, ℓ-2)` entries remain nonzero. -/
def IsPruning {k n ℓ : ℕ} (H : Fin k → Hypergraph n) (inL : Fin k → Bool)
    (A : Fin k → Finset (Fin n) → Finset (Fin n) → Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ) :
    Prop :=
  (∀ i C C' S T, A i C C' S T = 0 ∨ A i C C' S T = kikuchiBlock H inL i C C' S T) ∧
    ∀ i, inL i = true → ∀ j, inL j = false → ∀ e ∈ H i, ∀ e' ∈ H j, ∀ u ∈ e ∩ e',
      (univ.filter fun ST : LevelSet n ℓ × LevelSet n ℓ =>
          A i (e.erase u) (e'.erase u) ST.1 ST.2 ≠ 0).card = 2 * (2 * n - 4).choose (ℓ - 2)

/-- The pruned Kikuchi matrix `A = ∑_{i ∈ L} bᵢ ∑_{j ∈ R} bⱼ A_{i,j}` [AGKM23, Def. 4.8]. -/
def prunedMatrix {k n ℓ : ℕ} (H : Fin k → Hypergraph n) (inL : Fin k → Bool)
    (A : Fin k → Finset (Fin n) → Finset (Fin n) → Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ)
    (b : Fin k → Bool) : Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ :=
  ∑ i ∈ univ.filter (fun i => inL i = true), (sgn (b i) : ℝ) •
    ∑ j ∈ univ.filter (fun j => inL j = false), (sgn (b j) : ℝ) • sumShared H i j (A i)

/-- The number of edge occurrences containing each distinct pair is at most
`d`, counting an edge once for every matching index in which it appears. -/
def OccurrencePairDegreeBound {k n : ℕ} (H : Fin k → Hypergraph n) (d : ℕ) : Prop :=
  ∀ u v : Fin n, u ≠ v → (∑ i : Fin k, (H i).degree {u, v}) ≤ d

/-- **Spectral norm bound** [AGKM23, Lemma 4.9]: for one absolute constant `C` and every
pruning `A`, `𝔼_b ‖A‖₂ ≤ C · d · √(k ℓ log n)`.

**Deviation:** The paper uses Fact 2.5 (Matrix Khintchine), which is taken here as a named
hypothesis.

**Deviation:** The paper's pair degree counts hyperedge occurrences per matching index.
With distinct-union counting, repeating a fixed triple in every matching gives degree one
and expected spectral norm linear in `k` at level two for a balanced cut, contradicting
the `√k` bound. -/
theorem spectral_norm_bound (hK : MatrixKhintchine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n ℓ d : ℕ) (H : Fin k → Hypergraph n) (inL : Fin k → Bool)
      (A : Fin k → Finset (Fin n) → Finset (Fin n) → Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ),
      (∀ i, (H i).IsUniform 3) → (∀ i, (H i).IsMatching) →
      OccurrencePairDegreeBound H d → IsPruning H inL A → 2 ≤ n → 1 ≤ ℓ →
      avg (fun b => specNorm (prunedMatrix H inL A b)) ≤
        C * d * Real.sqrt (k * ℓ * Real.log n) := by
  sorry

/-- **Spectral certificate** [AGKM23, eq. (2)]: for every pruning `A`,
`val(f_{L,R}) ≤ (N / D) · ‖A‖₂` with `N = C(2n, ℓ)` and `D = 2 · C(2n-4, ℓ-2)`.
The hypotheses `2 ≤ ℓ ≤ 2n - 2` make `D` positive.

**Proof sketch.** For a sign assignment, index a vector by the level sets and give each
coordinate the product of the signs in that set. The product of two coordinates cancels the
signs of their common elements. Thus every surviving entry of a block contributes the sign
product of its two clauses. With exactly `D` such entries per block, the quadratic form of the
pruned matrix is `D · f_{L,R}(x)`. The vector has squared norm `N` because every coordinate
has magnitude one. Cauchy–Schwarz and the operator norm bound the quadratic form by
`N · ‖A‖₂`. Divide by `D` and maximize over sign assignments. -/
theorem spectral_certificate_bound {k n ℓ : ℕ} (H : Fin k → Hypergraph n)
    (huni : ∀ i, (H i).IsUniform 3) (hmatch : ∀ i, (H i).IsMatching) (inL b : Fin k → Bool)
    (A : Fin k → Finset (Fin n) → Finset (Fin n) → Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ)
    (hA : IsPruning H inL A) (hℓ : 2 ≤ ℓ) (hℓn : ℓ ≤ 2 * n - 2) :
    derivedVal H b inL ≤
      ((2 * n).choose ℓ : ℝ) / (2 * (2 * n - 4).choose (ℓ - 2)) *
        specNorm (prunedMatrix H inL A b) := by
  classical
  let N : ℝ := (2 * n).choose ℓ
  let D : ℝ := 2 * ((2 * n - 4).choose (ℓ - 2) : ℝ)
  let score (x : Fin n → Bool) (C : Finset (Fin n)) := ∏ v ∈ C, (sgn (x v) : ℝ)
  let lifted (x : Fin n → Bool) (S : Finset (DoubleCopy n)) := ∏ v ∈ S, (sgn (x v.1) : ℝ)
  let z (x : Fin n → Bool) (S : LevelSet n ℓ) := lifted x S.1
  let quad (x : Fin n → Bool) (M : Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ) :=
    ∑ S, ∑ T, z x S * M S T * z x T
  have hPositive : 0 < D := by
    have hChoose : (0 : ℝ) < ((2 * n - 4).choose (ℓ - 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact mul_pos (by norm_num) hChoose
  have hCard : (Fintype.card (LevelSet n ℓ) : ℝ) = N := by
    have h : Fintype.card (LevelSet n ℓ) = (2 * n).choose ℓ := by
      rw [Fintype.card_subtype]
      have hPowerset :
          (univ : Finset (Finset (DoubleCopy n))).filter (fun S => S.card = ℓ) =
            (univ : Finset (DoubleCopy n)).powersetCard ℓ := by
        ext S
        simp
      rw [hPowerset, card_powersetCard]
      simp [Fintype.card_prod, Nat.mul_comm]
    exact congrArg (fun a : ℕ => (a : ℝ)) h
  -- A sign product squares to one, so common elements cancel.
  have hSquare (x : Fin n → Bool) (S : Finset (DoubleCopy n)) :
      lifted x S * lifted x S = 1 := by
    dsimp only [lifted]
    rw [← prod_mul_distrib]
    refine prod_eq_one fun v _ => ?_
    cases x v.1 <;> norm_num [sgn]
  have hDiff (x : Fin n → Bool) (S T : Finset (DoubleCopy n)) :
      lifted x S * lifted x T = lifted x (symmDiff S T) := by
    have hSplit (P Q : Finset (DoubleCopy n)) :
        lifted x (P \ Q) * lifted x (P ∩ Q) = lifted x P := by
      calc
        _ = lifted x ((P \ Q) ∪ (P ∩ Q)) := (prod_union (disjoint_sdiff_inter P Q)).symm
        _ = _ := congrArg (lifted x) (sdiff_union_inter P Q)
    have hDisjoint : Disjoint (S \ T) (T \ S) := by
      refine disjoint_left.mpr fun v hv hv' => ?_
      exact (mem_sdiff.mp hv).2 (mem_sdiff.mp hv').1
    have hUnion : lifted x (symmDiff S T) = lifted x (S \ T) * lifted x (T \ S) :=
      prod_union hDisjoint
    rw [← hSplit S T, ← hSplit T S, inter_comm T S, hUnion]
    calc
      _ = (lifted x (S \ T) * lifted x (T \ S)) *
          (lifted x (S ∩ T) * lifted x (S ∩ T)) := by ring
      _ = _ := by rw [hSquare, mul_one]
  have hScore (x : Fin n → Bool) (C C' : Finset (Fin n))
      (S T : LevelSet n ℓ) (h : Linked C C' S.1 T.1) :
      z x S * z x T = score x C * score x C' := by
    have hLeft : lifted x (liftCopy1 C) = score x C :=
      prod_map C _ (fun v : DoubleCopy n => (sgn (x v.1) : ℝ))
    have hRight : lifted x (liftCopy2 C') = score x C' :=
      prod_map C' _ (fun v : DoubleCopy n => (sgn (x v.1) : ℝ))
    change lifted x S.1 * lifted x T.1 = _
    rw [hDiff, h.1, ← hDiff, hLeft, hRight]
  have hSum {ι : Type} (x : Fin n → Bool) (s : Finset ι)
      (M : ι → Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ) :
      quad x (∑ a ∈ s, M a) = ∑ a ∈ s, quad x (M a) := by
    simp only [quad, Matrix.sum_apply, mul_sum, sum_mul]
    calc
      _ = ∑ S, ∑ a ∈ s, ∑ T, z x S * M a S T * z x T :=
        sum_congr rfl (fun S _ => sum_comm)
      _ = _ := sum_comm
  have hSmul (x : Fin n → Bool) (r : ℝ) (M : Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ) :
      quad x (r • M) = r * quad x M := by
    simp only [quad, Matrix.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl (fun S _ => sum_congr rfl (fun T _ => by ring))
  -- Count the surviving entries before summing the blocks of the pruned matrix.
  have hBlock (x : Fin n → Bool) (i : Fin k) (hi : inL i = true)
      (j : Fin k) (hj : inL j = false) (e : Finset (Fin n)) (he : e ∈ H i)
      (e' : Finset (Fin n)) (he' : e' ∈ H j) (u : Fin n) (hu : u ∈ e ∩ e') :
      quad x (A i (e.erase u) (e'.erase u)) =
        D * (score x (e.erase u) * score x (e'.erase u)) := by
    let C := e.erase u
    let C' := e'.erase u
    let M := A i C C'
    let w := score x C * score x C'
    change (∑ S, ∑ T, z x S * M S T * z x T) = D * w
    rw [← Fintype.sum_prod_type']
    calc
      _ = ∑ p : LevelSet n ℓ × LevelSet n ℓ, if M p.1 p.2 ≠ 0 then w else 0 := by
        refine sum_congr rfl ?_
        intro p _
        by_cases hnz : M p.1 p.2 ≠ 0
        · obtain hz | hEq := hA.1 i C C' p.1 p.2
          · exact (hnz hz).elim
          let ok := Linked C C' p.1.1 p.2.1 ∧
            ((halfClauses H inL i).filter (· ⊆ p.1.1)).card ≤ 1 ∧
            ((halfClauses H inL i).filter (· ⊆ p.2.1)).card ≤ 1
          have hEntry : M p.1 p.2 = if ok then 1 else 0 := hEq
          have hOk : ok := by
            by_contra h
            exact hnz (hEntry.trans (if_neg h))
          rw [if_pos hnz, hEntry, if_pos hOk, mul_one]
          exact hScore x C C' p.1 p.2 hOk.1
        · rw [if_neg hnz, not_ne_iff.mp hnz, mul_zero, zero_mul]
      _ = _ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hCount := hA.2 i hi j hj e he e' he' u hu
        have hCast : ((univ.filter fun p : LevelSet n ℓ × LevelSet n ℓ =>
            M p.1 p.2 ≠ 0).card : ℝ) = D := by
          change _ = (2 : ℝ) * ((2 * n - 4).choose (ℓ - 2) : ℝ)
          exact_mod_cast hCount
        rw [hCast]
  have hIdentity (x : Fin n → Bool) :
      quad x (prunedMatrix H inL A b) = D * derivedPoly H b inL x := by
    unfold prunedMatrix sumShared derivedPoly
    simp only [hSum, hSmul, Int.cast_mul, Int.cast_prod, mul_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      sum_congr rfl fun e he => sum_congr rfl fun e' he' => sum_congr rfl fun u hu => ?_
    rw [hBlock x i (mem_filter.mp hi).2 j (mem_filter.mp hj).2 e he e' he' u hu]
    dsimp only [score]
    ring
  -- Apply the operator norm estimate to the vector of sign products.
  have hOperator (x : Fin n → Bool) (M : Matrix (LevelSet n ℓ) (LevelSet n ℓ) ℝ) :
      quad x M ≤ N * specNorm M := by
    let v : EuclideanSpace ℝ (LevelSet n ℓ) := WithLp.toLp 2 (z x)
    let op := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
    have hNorm : ‖v‖ ^ 2 = N := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        _ = ∑ _ : LevelSet n ℓ, (1 : ℝ) := by
          refine sum_congr rfl fun S _ => ?_
          change ‖z x S‖ ^ 2 = 1
          rw [Real.norm_eq_abs, sq_abs, pow_two]
          exact hSquare x S.1
        _ = (Fintype.card (LevelSet n ℓ) : ℝ) := by simp
        _ = N := hCard
    have hInner : inner ℝ v (op v) = quad x M := by
      change inner ℝ (WithLp.toLp 2 (z x))
        (Matrix.toEuclideanLin M (WithLp.toLp 2 (z x))) = _
      rw [Matrix.toEuclideanLin_apply_piLp_toLp, EuclideanSpace.inner_toLp_toLp]
      simp only [quad, Matrix.mulVec, dotProduct, star_trivial, sum_mul]
      exact sum_congr rfl (fun S _ => sum_congr rfl (fun T _ => by ring))
    calc
      _ = inner ℝ v (op v) := hInner.symm
      _ ≤ ‖v‖ * ‖op v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖op‖ * ‖v‖) := mul_le_mul_of_nonneg_left (op.le_opNorm _) (norm_nonneg _)
      _ = _ := by
        change ‖v‖ * (‖op‖ * ‖v‖) = N * ‖op‖
        rw [← hNorm]
        ring
  have hBound : derivedVal H b inL ≤ N / D * specNorm (prunedMatrix H inL A b) := by
    unfold derivedVal
    refine (sup'_le_iff _ _).mpr fun x _ => ?_
    have h := hOperator x (prunedMatrix H inL A b)
    rw [hIdentity] at h
    calc
      _ ≤ (N * specNorm (prunedMatrix H inL A b)) / D :=
        (le_div_iff₀ hPositive).2 (by simpa only [mul_comm D] using h)
      _ = _ := by rw [div_mul_eq_mul_div]
  exact hBound

/-- **3-XOR refutation** [AGKM23, Lemma 3.4]: for 3-uniform matchings `H₁, …, H_k` on `[n]`
whose union has every pair degree at most `d`,
`𝔼_b[val(f_b)] ≤ C · n · √k · d · (nk)^{1/8} · log^{1/4} n` for one absolute constant `C`.
**Deviation:** the hypothesis `c · k ≤ n` is not in the lemma's statement; the proof needs it
(the footnote to [AGKM23, Def. 4.4] uses `k ≤ n/c'` to get level `ℓ ≥ 2`).

**Deviation:** The paper uses Fact 2.5 (Matrix Khintchine), which is taken here as a named
hypothesis.

**Deviation:** The paper's pair degree counts hyperedge occurrences per matching index.
With distinct-union counting, repeating a fixed triple in every matching gives degree one
and expected spectral norm linear in `k` at level two for a balanced cut, contradicting
the `√k` bound. -/
theorem three_xor_refutation (hK : MatrixKhintchine) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (k n d : ℕ) (H : Fin k → Hypergraph n),
      (∀ i, (H i).IsUniform 3) → (∀ i, (H i).IsMatching) →
      OccurrencePairDegreeBound H d → 2 ≤ n → 0 < k → c * k ≤ n →
      avg (fun b => xorValRaw H b) ≤
        C * n * Real.sqrt k * d * ((n : ℝ) * k) ^ ((1 : ℝ) / 8) * Real.log n ^ ((1 : ℝ) / 4) := by
  sorry

/-- A randomized decoder making at most `q` adaptive queries: a finite probability
distribution over decision trees of depth at most `q`. -/
structure QueryDecoder (q n : ℕ) where
  /-- The random seeds. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The probability of each seed. -/
  weight : ι → ℝ
  weight_nonneg : ∀ t, 0 ≤ weight t
  weight_sum : ∑ t, weight t = 1
  /-- The query strategy for each seed. -/
  tree : ι → DecisionTree n
  depth_le : ∀ t, (tree t).depth ≤ q

/-- The probability that the decoder outputs `bit` on the received word `y`. -/
def QueryDecoder.successProb {q n : ℕ} (D : QueryDecoder q n) (y : Fin n → Bool) (bit : Bool) :
    ℝ :=
  letI := D.fintype
  ∑ t, D.weight t * if (D.tree t).eval y = bit then 1 else 0

/-- A `(q, δ, ε)`-locally decodable code [AGKM23, Def. 2.2]: for every message `b`, index `i`
and word `y` within Hamming distance `δn` of `code b`, decoder `i` makes at most `q` queries to
`y` and outputs `bᵢ` with probability at least `1/2 + ε`. -/
structure LDC (q k n : ℕ) (δ ε : ℝ) where
  /-- The encoding map. -/
  code : (Fin k → Bool) → Fin n → Bool
  /-- The decoder for each message bit. -/
  decoder : Fin k → QueryDecoder q n
  correct : ∀ (b : Fin k → Bool) (i : Fin k) (y : Fin n → Bool),
    (hammingDist y (code b) : ℝ) ≤ δ * n → 1 / 2 + ε ≤ (decoder i).successProb y (b i)

/-- **Normal form** [AGKM23, Fact 2.4]: for each `q` there is a constant `c` such that every
`(q, δ, ε)`-LDC yields a `(q, δ', ε')`-normally decodable code of length at most `c · n`, with
`δ' ≥ εδ / (3q² 2^{q-1})` and `ε' ≥ ε / 2^{2q}`. -/
theorem normal_form_reduction (q : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (k n : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε → ∀ _C : LDC q k n δ ε,
      ∃ (n' : ℕ) (L : NormalLDCq q k n'), n' ≤ c * n ∧
        ε * δ / (3 * q ^ 2 * 2 ^ (q - 1)) ≤ L.delta ∧ ε / 2 ^ (2 * q) ≤ L.epsilon := by
  sorry

/-- **Main theorem, normal form** [AGKM23, Thm. 1 for normally decodable codes]: there is one
absolute constant `C` such that every `(3, δ, ε)`-normally decodable code satisfies
`k³ ≤ C · n · log⁶ n / (ε¹⁶ δ¹⁶)`.

**Deviation:** The paper uses Fact 2.5 (Matrix Khintchine), which is taken here as a named
hypothesis. -/
theorem main_theorem_ldc_lower_bound (hK : MatrixKhintchine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (L : NormalLDC k n) (code : (Fin k → Bool) → Fin n → Bool),
      Decodes L code → 2 ≤ n →
      (k : ℝ) ^ 3 ≤ C * n * Real.log n ^ 6 / (L.epsilon ^ 16 * L.delta ^ 16) := by
  sorry

/-- The `ℓ`-subsets of the original coordinate set [AGKM23, Def. 5.3]. -/
private abbrev EvenLevelSet (n ℓ : ℕ) := {S : Finset (Fin n) // S.card = ℓ}

open Classical in
/-- The single-copy pruned matrix of one matching [AGKM23, Def. 5.3]. -/
private def evenKikuchiBlock {n ℓ : ℕ} (J : Hypergraph n) :
    Matrix (EvenLevelSet n ℓ) (EvenLevelSet n ℓ) ℝ :=
  Matrix.of fun S T =>
    if symmDiff S.1 T.1 ∈ J ∧
      (∀ E ∈ J, E ≠ symmDiff S.1 T.1 →
        (symmDiff S.1 E).card ≠ ℓ ∧ (symmDiff T.1 E).card ≠ ℓ)
    then 1 else 0

/-- The sign-weighted sum of single-copy matching matrices [AGKM23, Def. 5.3]. -/
private def evenKikuchiMatrix {k n ℓ : ℕ} (H : Fin k → Hypergraph n)
    (b : Fin k → Bool) : Matrix (EvenLevelSet n ℓ) (EvenLevelSet n ℓ) ℝ :=
  ∑ i, (sgn (b i) : ℝ) • evenKikuchiBlock (H i)

/-- **Even-`q` lower bound, normal form** [AGKM23, Thm. 5.1(1) for normally decodable
codes]: for each even `q ≥ 2` there is a constant `C`, depending only on `q`, such that every
`(q, δ, ε)`-normally decodable code satisfies `k ≤ C · n^{1-2/q} · log n / (ε² δ²)`.

**Deviation:** The paper uses Fact 2.5 (Matrix Khintchine), which is taken here as a named
hypothesis. -/
theorem even_q_ldc_lower_bound (hK : MatrixKhintchine) (q : ℕ) (hq : 2 ≤ q) (hq_even : Even q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (L : NormalLDCq q k n), 2 ≤ n →
      (k : ℝ) ≤ C * (n : ℝ) ^ (1 - 2 / (q : ℝ)) * Real.log n / (L.epsilon ^ 2 * L.delta ^ 2) := by
  sorry

end KikuchiLDC.Faithful
