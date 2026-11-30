/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjectures.ErdosProblems.«358»

/-!
# The odd-divisor identity from Erdős Problem 358

For a positive integer, its representations as a sum of consecutive positive integers correspond
to its odd divisors. This proof uses the definitions from the Formal Conjectures module and handles
zero according to its counting conventions.

*References:*
- [Erdős Problem 358](https://www.erdosproblems.com/358)
- [Formal Conjectures module used to verify this proof](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/358.lean)
-/

@[expose] public section

namespace Erdos358.Proof

open Finset

@[category API, AMS 11]
private theorem two_mul_sum_Icc (u v : ℕ) :
    2 * ∑ i ∈ Icc u v, i = (v + 1 - u) * (u + v) := by
  by_cases huv : u ≤ v
  · rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range (fun i : ℕ => i)]
    rw [sum_add_distrib (f := fun _ => u) (g := fun i => i), sum_const, card_range, Nat.nsmul_eq_mul]
    have h := sum_range_id_mul_two (v + 1 - u)
    have hs : v + 1 - u - 1 + 2 * u = u + v := by omega
    nlinarith only [h, congrArg ((v + 1 - u) * ·) hs]
  · rw [Icc_eq_empty (by omega), sum_empty, show v + 1 - u = 0 by omega]
    simp

private abbrev FactorPairs (n : ℕ) :=
  {p : ℕ × ℕ // p.1 < p.2 ∧ p.1 % 2 ≠ p.2 % 2 ∧ p.1 * p.2 = 2 * n}

-- The two factors are the length of the interval and the sum of its endpoints.
private def intervalEquivFactorPairs {n : ℕ} (hn : 0 < n) :
    intervalRepresentations id n ≃ FactorPairs n where
  toFun := by
    rintro ⟨⟨u, v⟩, hu, hv, hsum⟩
    have huv : u ≤ v := by
      by_contra! h
      simp [Icc_eq_empty (not_le.mpr h), Nat.ne_of_gt hn] at hsum
    exact ⟨(v + 1 - u, u + v), by dsimp; omega, by dsimp; omega,
      by rw [← two_mul_sum_Icc]; exact congrArg (2 * ·) hsum.symm⟩
  invFun := by
    rintro ⟨⟨l, s⟩, hls, hp, hprod⟩
    dsimp at hls hp hprod
    have hl : 0 < l := Nat.pos_of_ne_zero fun h => by simp [h, Nat.ne_of_gt hn] at hprod
    refine ⟨((s + 1 - l) / 2, (s + l - 1) / 2), by omega, by omega, ?_⟩
    have hlen : (s + l - 1) / 2 + 1 - (s + 1 - l) / 2 = l := by omega
    have hsum : (s + 1 - l) / 2 + (s + l - 1) / 2 = s := by omega
    have h := two_mul_sum_Icc ((s + 1 - l) / 2) ((s + l - 1) / 2)
    rw [hlen, hsum, hprod] at h
    exact (Nat.eq_of_mul_eq_mul_left (by decide) h).symm
  left_inv := by
    rintro ⟨⟨u, v⟩, hu, hv, hsum⟩
    have huv : u ≤ v := by
      by_contra! h
      simp [Icc_eq_empty (not_le.mpr h), Nat.ne_of_gt hn] at hsum
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨l, s⟩, hls, hp, hprod⟩
    dsimp at hls hp hprod
    have hl : 0 < l := Nat.pos_of_ne_zero fun h => by simp [h, Nat.ne_of_gt hn] at hprod
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

@[category API, AMS 11]
private theorem oddFactor_dvd_and_complement {n d e : ℕ} (hp : d * e = 2 * n)
    (hd : Odd d) (he : ¬ Odd e) : d ∣ n ∧ 2 * (n / d) = e := by
  rw [Nat.odd_iff] at hd he
  have he' : e = 2 * (e / 2) := by omega
  have hn : n = d * (e / 2) := by nlinarith only [hp, congrArg (d * ·) he']
  exact ⟨⟨e / 2, hn⟩, by rw [hn, Nat.mul_div_cancel_left _ (by omega), ← he']⟩

private def oddDivisorsEquivFactorPairs {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.filter Odd : Finset ℕ) ≃ FactorPairs n where
  toFun := by
    rintro ⟨d, hd⟩
    have hdvd := (Finset.mem_filter.mp hd).1
    have hmod := Nat.odd_iff.mp (Finset.mem_filter.mp hd).2
    let e := 2 * (n / d)
    have he : e % 2 = 0 := by dsimp [e]; omega
    have hprod : d * e = 2 * n := by
      rw [show d * e = 2 * (n / d * d) by dsimp [e]; ac_rfl,
        Nat.div_mul_cancel (Nat.mem_divisors.mp hdvd).1]
    refine ⟨(min d e, max d e), ?_⟩
    dsimp
    rcases le_total d e with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨by omega, by omega, hprod⟩
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨by omega, by omega, (mul_comm e d).trans hprod⟩
  invFun := by
    rintro ⟨⟨l, s⟩, h⟩
    refine ⟨if Odd l then l else s, ?_⟩
    obtain ⟨_, hp, hprod⟩ := h
    dsimp at hp hprod
    simp only [Finset.mem_filter, Nat.mem_divisors]
    split_ifs with h
    · have hs : ¬ Odd s := by simp only [Nat.odd_iff] at h ⊢; omega
      exact ⟨⟨(oddFactor_dvd_and_complement hprod h hs).1, hn⟩, h⟩
    · have hs : Odd s := by simp only [Nat.odd_iff] at h ⊢; omega
      exact ⟨⟨(oddFactor_dvd_and_complement ((mul_comm s l).trans hprod) hs h).1, hn⟩, hs⟩
  left_inv := by
    rintro ⟨d, hd⟩
    have ho := (Finset.mem_filter.mp hd).2
    have he : ¬ Odd (2 * (n / d)) := by simp [Nat.odd_iff]
    apply Subtype.ext
    change (if Odd (min d (2 * (n / d))) then min d (2 * (n / d)) else max d (2 * (n / d))) = d
    rcases le_total d (2 * (n / d)) with h | h
    · simp [min_eq_left h, ho]
    · simp [min_eq_right h, max_eq_left h, he]
  right_inv := by
    rintro ⟨⟨l, s⟩, hls, hp, hprod⟩
    dsimp at hls hp hprod
    apply Subtype.ext
    by_cases h : Odd l
    · have hs : ¬ Odd s := by simp only [Nat.odd_iff] at h ⊢; omega
      change (min (if Odd l then l else s) _, max (if Odd l then l else s) _) = (l, s)
      simp [h, (oddFactor_dvd_and_complement hprod h hs).2, min_eq_left hls.le, max_eq_right hls.le]
    · have hs : Odd s := by simp only [Nat.odd_iff] at h ⊢; omega
      change (min (if Odd l then l else s) _, max (if Odd l then l else s) _) = (l, s)
      simp [h, (oddFactor_dvd_and_complement ((mul_comm s l).trans hprod) hs h).2,
        min_eq_right hls.le, max_eq_left hls.le]

/--
When $A_n = n$, the function $f$ counts the odd divisors of each positive integer $n$.
At $n = 0$, the representation set is infinite and `Nat.divisors 0` is empty, so both counts are $0$.
-/
theorem f_id : f id = fun n ↦ #{d ∈ n.divisors | Odd d} := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hinf : (intervalRepresentations id 0).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k + 2, 1)) ?_ ?_
      · intro a b h
        have := congrArg Prod.fst h
        dsimp at this
        omega
      · intro k
        exact ⟨by omega, by decide, by simp⟩
    rw [f, @Nat.card_eq_zero_of_infinite _ hinf.to_subtype]
    simp
  · rw [f, Nat.card_congr (intervalEquivFactorPairs hn |>.trans
      (oddDivisorsEquivFactorPairs hn.ne').symm)]
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end Erdos358.Proof
