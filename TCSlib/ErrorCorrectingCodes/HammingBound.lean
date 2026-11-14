/-
Copyright (c) 2026 TCSlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TCSlib.ErrorCorrectingCodes.Basic

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

set_option linter.unusedSectionVars false

/-!
# Hamming Bound

This file establishes the **Hamming bound** (also called the sphere-packing bound): for a code
`C` of block-length `n` and minimum distance `d` over a `q`-ary alphabet `α`,

  |C| · Vol(n, ⌊(d-1)/2⌋) ≤ |α|^n,

where `Vol(n, t) = Σ_{i=0}^{t} C(n,i) · (|α|-1)^i` is the volume of a Hamming ball of
radius `t`.

## Main Results

* `hamming_ball_size` : the exact volume formula for Hamming balls.
* `hamming_ball_non_intersect` : balls of radius `⌊(d-1)/2⌋` around distinct codewords
  of a code with minimum distance `d` are disjoint.
* `hamming_bound` : the Hamming (sphere-packing) bound.

## References

* [GRS25] V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*, draft textbook,
  2025/26.

-/

open Set Filter Asymptotics Finset

namespace ErrorCorrectingCodes
namespace Codeword

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [Field α]
variable {n k : ℕ}

omit [Nonempty α] in
omit [Field α] in
/-- The codewords whose set of positions differing from `c` is exactly `S` number
    `(|α|-1)^|S|`: each position in `S` holds one of the `|α|-1` symbols other than `c i`,
    and each position outside `S` must hold `c i`. -/
private lemma card_diffSet_eq (c : Codeword n α) (S : Finset (Fin n)) :
    (Finset.univ.filter (fun w : Codeword n α => Finset.univ.filter (fun i => w i ≠ c i) = S)).card
      = (Fintype.card α - 1) ^ S.card := by
  have h : Finset.univ.filter (fun w : Codeword n α => Finset.univ.filter (fun i => w i ≠ c i) = S)
      = Fintype.piFinset (fun i => if i ∈ S then Finset.univ.erase (c i) else {c i}) := by
    ext w
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro rfl i
      split_ifs with h1
      · rw [Finset.mem_erase]
        exact ⟨(Finset.mem_filter.mp h1).2, Finset.mem_univ _⟩
      · rw [Finset.mem_singleton]
        by_contra h2
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · intro hw
      ext i
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      have hwi : w i ∈ (if i ∈ S then Finset.univ.erase (c i) else {c i}) := hw i
      by_cases hi : i ∈ S
      · rw [if_pos hi, Finset.mem_erase] at hwi
        exact ⟨fun _ => hi, fun _ => hwi.1⟩
      · rw [if_neg hi, Finset.mem_singleton] at hwi
        exact ⟨fun h => absurd hwi h, fun h => absurd h hi⟩
  rw [h, Fintype.card_piFinset]
  have hfac : ∀ i, (if i ∈ S then Finset.univ.erase (c i) else ({c i} : Finset α)).card
      = if i ∈ S then Fintype.card α - 1 else 1 := by
    intro i
    split_ifs
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · exact Finset.card_singleton _
  simp only [hfac]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

omit [Nonempty α] in
omit [Field α] in
/-- **Sphere size**: for any centre `c`, exactly `C(n,d) · (|α|-1)^d` codewords lie at Hamming
    distance exactly `d` from `c`. [GRS25, Def 3.3.2] (the summands of the volume formula).

    **Proof sketch.** Group the words at distance `d` by the set `S` of positions where they
    differ from `c`; `S` ranges over the `C(n,d)` subsets of size `d`, and each group has
    `(|α|-1)^d` words (`card_diffSet_eq`). No algebraic structure on the alphabet is used. -/
lemma hamming_sphere_card (c : Codeword n α) (d : ℕ) :
    (Finset.univ.filter (fun w : Codeword n α => hamming_distance w c = d)).card
      = Nat.choose n d * (Fintype.card α - 1) ^ d := by
  have hmaps : ((Finset.univ.filter (fun w : Codeword n α => hamming_distance w c = d) :
      Finset (Codeword n α)) : Set (Codeword n α)).MapsTo
      (fun w => Finset.univ.filter (fun i => w i ≠ c i))
      (Finset.powersetCard d (Finset.univ : Finset (Fin n))) := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hw.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl (g := fun _ => (Fintype.card α - 1) ^ d) ?_]
  · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro S hS
    try dsimp only
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.filter_filter]
    rw [Finset.filter_congr (q := fun w : Codeword n α =>
      Finset.univ.filter (fun i => w i ≠ c i) = S) ?_]
    · rw [card_diffSet_eq, hS.2]
    · intro w _
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        show (Finset.univ.filter (fun i => w i ≠ c i)).card = d
        rw [h, hS.2]

omit [Nonempty α] in
omit [Field α] in
/-- **Volume formula**: the Hamming ball of radius `l` centred at any codeword has exactly
    `Σ_{i=0}^{l} C(n,i) · (|α|-1)^i` elements. [GRS25, Def 3.3.2]. -/
theorem hamming_ball_size (n l : ℕ) :
    ∀ c : Codeword n α,
      (hamming_ball l c).card =
        Finset.sum (Finset.range (l + 1)) (λ i => Nat.choose n i * (Fintype.card α - 1)^i) := by {
  intro c
  simp

  have h_card_dist_eq : ∀ d, {c' : Codeword n α | hamming_distance c' c = d}.toFinset.card = Nat.choose n d * (Fintype.card α - 1)^d := by
    intro d
    rw [Set.toFinset_setOf]
    exact hamming_sphere_card c d

  induction l
  · simp [hamming_distance]
    refine (Fintype.existsUnique_iff_card_one fun x => x = c).mp ?_
    simp
  · expose_names

    rw[Nat.succ_add]
    rw[Finset.sum_range_succ]
    rw[← h]

    have : Fintype.card { x // hamming_distance x c ≤n_1+ 1 } = Fintype.card { x // hamming_distance x c ≤n_1} + Fintype.card { x // hamming_distance x c = n_1 + 1} := by
      have : fun x ↦ hamming_distance x c ≤ n_1 + 1 = fun x ↦ hamming_distance x c ≤ n_1 ∨ hamming_distance x c = n_1 + 1 := by
        ext x
        constructor
        · intros h_d1
          apply Nat.eq_or_lt_of_le at h_d1
          rcases h_d1 with hl | hr
          right
          exact hl
          left
          linarith
        · intros h_or
          rcases h_or with hl | hr
          linarith
          linarith

      have : {x // hamming_distance x c ≤ n_1 + 1} = {x // hamming_distance x c ≤ n_1 ∨ hamming_distance x c = n_1 + 1 } := by exact congrArg Subtype this

      have : Fintype.card {x // hamming_distance x c ≤ n_1 + 1} = Fintype.card {x // hamming_distance x c ≤ n_1 ∨ hamming_distance x c = n_1 + 1 } := by exact Fintype.card_congr' this

      rw[this]

      have : Disjoint (fun x ↦ hamming_distance x c ≤ n_1)  (fun x ↦ hamming_distance x c = n_1 + 1) := by
        apply Pi.disjoint_iff.2
        intros c'
        simp
        intro hc'
        linarith

      apply Fintype.card_subtype_or_disjoint
      exact this

    rw[Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype] at this
    rw[this]
    simp
    have : {c' : Codeword n α | hamming_distance c' c = n_1 + 1}.toFinset.card = Nat.choose n (n_1 + 1) * (Fintype.card α - 1)^(n_1 + 1) := by exact h_card_dist_eq (n_1 + 1)
    simp at this
    linarith
}

omit [Nonempty α] in
omit [Field α] in
/-- Hamming balls of radius `⌊(d-1)/2⌋` around distinct codewords of a code with minimum
    distance `d` are disjoint: no point can lie within that radius of two distinct codewords.
    [GRS25, proof of Thm 1.7.2].

    **Proof sketch.** Suppose a word lies within distance ⌊(d−1)/2⌋ of two distinct codewords.
    By the triangle inequality the two codewords are then within distance 2⌊(d−1)/2⌋ ≤ d − 1 of
    each other, contradicting minimum distance d. -/
lemma hamming_ball_non_intersect {d} (C : Code n α) (h : distance C d) (h' : 0 < d) :
    ∀ c₁ c₂ : Codeword n α, (c₁ ∈ C ∧ c₂ ∈ C ∧ c₁ ≠ c₂) →
      ∀ c' : Codeword n α,
        c' ∈ (hamming_ball (Nat.floor (((d : ℝ)-1)/2)) c₁) →
        c' ∉  (hamming_ball (Nat.floor (((d : ℝ)-1)/2)) c₂) := by {
  intros c₁ c₂ hc₁₂ c' hc'

  dsimp [hamming_ball, hamming_distance] at *

  have h_dist_c₁₂ : hamming_distance c₁ c₂ ≥ d := by exact h.2 c₁ hc₁₂.1 c₂ hc₁₂.2.1 hc₁₂.2.2

  have h_dist_c₁' : (hamming_distance c₁ c') ≤ (Nat.floor (((d : ℝ)-1)/2)) := by
    apply Set.mem_toFinset.1 at hc'
    simp at hc'
    rw[hammingDist_comm c' c₁] at hc'
    exact hc'

  by_contra h_dist_c'₂
  apply Set.mem_toFinset.1 at h_dist_c'₂
  simp at h_dist_c'₂

  have : (Nat.floor (((d : ℝ)-1)/2)) ≤ ((d : ℝ)-1)/2 := by
    apply Nat.floor_le
    apply div_nonneg
    simp
    exact h'
    linarith

  have : (Nat.floor (((d : ℝ)-1)/2)) + (Nat.floor (((d : ℝ)-1)/2)) ≤ ((d - (1 : ℕ) ) : ℝ) := by simp; linarith

  have : ((Nat.floor (((d : ℝ)-1)/2)) + (Nat.floor (((d : ℝ)-1)/2))) < d := by
    suffices (Nat.floor (((d : ℝ)-1)/2)) + (Nat.floor (((d : ℝ)-1)/2)) ≤ d - 1 by {
      exact Nat.lt_of_le_pred h' this
    }
    rw[← Nat.cast_sub] at this
    rw[← Nat.cast_add] at this
    exact Nat.cast_le.1 this
    linarith

  have h_cont : hamming_distance c₁ c₂ < d := by
    simp [hamming_distance] at *
    calc
      hammingDist c₁ c₂ ≤ hammingDist c₁ c' + hammingDist c' c₂ := by exact hammingDist_triangle c₁ c' c₂
      _                 ≤ (Nat.floor (((d : ℝ)-1)/2)) + (Nat.floor (((d : ℝ)-1)/2))    := by linarith [h_dist_c₁', h_dist_c'₂]
      _                 < d                                     := by linarith[this]

  linarith
}

omit [Nonempty α] in
omit [Field α] in
/-- Helper: Hamming balls of radius `⌊(d-1)/2⌋` around distinct codewords are pairwise
    disjoint as `Finset`s. -/
lemma hamming_ball'_disjoint {d} (C : Code n α) (h : distance C d) (h' : 0 < d) :
    ∀ c₁ c₂ : Codeword n α, (c₁ ∈ C ∧ c₂ ∈ C ∧ c₁ ≠ c₂) →
      Disjoint (hamming_ball (Nat.floor (((d : ℝ) - 1)/2)) c₁)
               (hamming_ball (Nat.floor (((d : ℝ)-1)/2)) c₂) := by {
  intros c₁ c₂ hc₁₂
  dsimp [hamming_ball]
  apply Set.disjoint_toFinset.2
  apply Set.disjoint_iff.2
  intros c' hc'
  simp at *
  rcases hc' with ⟨hc'₁, hc'₂⟩
  have : c' ∈ (hamming_ball (Nat.floor (((d : ℝ)-1)/2)) c₁) := by
    dsimp [hamming_ball]
    apply Set.mem_toFinset.2
    simp
    exact hc'₁

  apply hamming_ball_non_intersect C h h' c₁ c₂ hc₁₂ c'
  exact this
  simp
  exact hc'₂
}

omit [Nonempty α] in
omit [Field α] in
/-- **Hamming bound** (sphere-packing bound): a code `C` of block-length `n` and minimum
    distance `d` over an alphabet `α` with `|α| > 1` satisfies
    `|C| ≤ |α|^n / Vol(n, ⌊(d-1)/2⌋)`. [GRS25, Thm 1.7.2].

    **Proof sketch.** The balls of radius ⌊(d−1)/2⌋ around the codewords are pairwise disjoint
    (`hamming_ball_non_intersect`), and each has exactly Vol(n, ⌊(d−1)/2⌋) elements
    (`hamming_ball_size`). Their disjoint union sits inside the |α|ⁿ words of length n, so |C| ·
    Vol(n, ⌊(d−1)/2⌋) ≤ |α|ⁿ; divide. -/
theorem hamming_bound (n d : ℕ) (C : Code n α) (h : distance C d) (h'' : Fintype.card α > 1)
    (hd : 0 < d) :
    C.card ≤ Fintype.card α ^ n /
      (Finset.sum (Finset.range ((Nat.floor (((d : ℝ)-1)/2)) + 1))
        (λ i => Nat.choose n i * (Fintype.card α - 1)^i)) := by {
  have h1 : 0 < Finset.sum (Finset.range ((Nat.floor (((d : ℝ)-1)/2)) + 1)) (λ i=> Nat.choose n i * (Fintype.card α - 1)^i) := by
    apply Finset.sum_pos
    intros i hi
    apply mul_pos
    · apply Nat.choose_pos
      have : (Nat.floor (((d : ℝ)-1)/2)) + 1 ≤ d := by
        suffices (Nat.floor (((d : ℝ)-1)/2)) ≤ d - 1 by exact Nat.add_le_of_le_sub hd this
        suffices (Nat.floor (((d : ℝ)-1)/2)) ≤ ((d - (1 : ℕ) ) : ℝ) by{
          rw[← Nat.cast_sub] at this
          exact Nat.cast_le.1 this
          exact hd
        }
        calc
          (Nat.floor (((d : ℝ)-1)/2)) ≤ ((d : ℝ)-1)/2        := by {
            apply Nat.floor_le
            apply div_nonneg
            simp
            exact hd
            linarith
          }
          _                           ≤ ((d - (1 : ℕ) ) : ℝ) := by {
            simp
            linarith
          }
      calc
        i ≤ ((Nat.floor (((d : ℝ)-1)/2)) + 1)  := by linarith [Finset.mem_range.1 hi]
        _ ≤ d  := by exact this
        _ ≤ n  := by exact dist_le_length C d h
    · apply Nat.pow_pos
      simp
      exact h''
    simp


  suffices C.card * (Finset.sum (Finset.range ((Nat.floor (((d : ℝ)-1)/2)) + 1)) (λ i=> Nat.choose n i * (Fintype.card α - 1)^i)) ≤ Fintype.card α ^ n by exact (Nat.le_div_iff_mul_le h1).mpr this

  let S : Finset (Codeword n α) := Finset.univ
  have h_Scard: S.card = Fintype.card α ^ n := by simp[S]

  have h_disjoint : (C : Set (Codeword n α)).PairwiseDisjoint (fun c ↦ (hamming_ball (Nat.floor (((d:ℝ)-1)/2)) c)) := by
    intros x hx y hy hxy
    simp at hx hy
    exact hamming_ball'_disjoint C h hd x y ⟨hx, hy, hxy⟩

  let SU : Finset (Codeword n α) := Finset.disjiUnion C (fun c ↦ (hamming_ball (Nat.floor (((d:ℝ)-1)/2)) c)) h_disjoint


  have h_SUcard : SU.card = C.card * (Finset.sum (Finset.range ((Nat.floor (((d : ℝ)-1)/2)) + 1)) (λ i=> Nat.choose n i * (Fintype.card α - 1)^i)) := by
    rw[Finset.card_disjiUnion]
    apply Finset.sum_eq_card_nsmul
    exact fun a _ => hamming_ball_size n (Nat.floor (((d : ℝ)-1)/2)) a

  calc
    (C.card * Finset.sum (Finset.range ((Nat.floor (((d : ℝ)-1)/2)) + 1)) fun i => Nat.choose n i * (Fintype.card α - 1) ^ i) = SU.card := by exact h_SUcard.symm
    _                                                                                                            ≤ S.card  := by exact Finset.card_le_univ SU
    _                                                                                                            = Fintype.card α ^ n   := by exact h_Scard


}

end Codeword
end ErrorCorrectingCodes
