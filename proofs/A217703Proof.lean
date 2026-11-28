import FormalConjectures.OEIS.«217703»

/-!
# A sign counterexample for OEIS A217703

Sun's proposed sign pattern predicts a negative value at index $81935$. The positive
term was reported in [this MathOverflow discussion](https://mathoverflow.net/q/481696).
This file certifies its sign for the sequence defined in Formal Conjectures.

At index $k=n+1$ we enclose two numbers with integer intervals. The first is
$2^{64}a(k)/(k!)^2$. The second is $2^{64}k(a(k)-k^2a(k-1))/(k!)^2$.
Keeping the denominator positive lets us prove enclosure by integer inequalities.
-/

namespace OeisA217703.SignCertificate

def numerator (n : ℕ) : ℤ := 2 ^ 64 * a (n + 1)

def slope (n : ℕ) : ℤ :=
  let k : ℤ := (n : ℤ) + 1
  2 ^ 64 * (k * (a (n + 1) - k ^ 2 * a n))

def denominator (n : ℕ) : ℤ := (↑((n + 1).factorial) : ℤ) ^ 2

theorem update (n : ℕ) (k : ℤ) (hk : k = (n : ℤ) + 1) :
    numerator (n + 1) = k * (k + 2) * numerator n + k * slope n ∧
    slope (n + 1) = (k + 1) * (-numerator n + k * slope n) ∧
    denominator (n + 1) = (k + 1) ^ 2 * denominator n := by
  subst k
  constructor
  · unfold numerator slope
    rw [show a (n + 1 + 1) = _ from a.eq_3 n]
    ring
  constructor
  · unfold numerator slope
    push_cast
    rw [show a (n + 1 + 1) = _ from a.eq_3 n]
    ring
  · unfold denominator
    rw [Nat.factorial_succ (n + 1)]
    push_cast
    ring

theorem rounded {lo hi den scale x : ℤ} (hden : 0 < den) (hscale : 0 ≤ scale)
    (hlo : lo * scale ≤ x) (hhi : x ≤ hi * scale) :
    lo / den * (den * scale) ≤ x ∧ x ≤ -((-hi) / den) * (den * scale) := by
  constructor
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (Int.ediv_mul_le lo hden.ne') hscale).trans hlo
  · calc
      x ≤ hi * scale := hhi
      _ = -((-hi) * scale) := by ring
      _ ≤ -(((-hi) / den) * den * scale) :=
        neg_le_neg (mul_le_mul_of_nonneg_right (Int.ediv_mul_le (-hi) hden.ne') hscale)
      _ = _ := by ring

structure Box where
  uLo : Int
  uHi : Int
  dLo : Int
  dHi : Int
  deriving DecidableEq

def initial : Box := ⟨0, 0, -(2 ^ 64), -(2 ^ 64)⟩

def step (n : Nat) (s : Box) : Box :=
  let m := Int.ofNat n + 1
  let k := Int.ofNat n
  let v := k * (k + 2)
  let uLo := (v * s.uLo + k * s.dLo) / m ^ 2
  let uHi := -((-(v * s.uHi + k * s.dHi)) / m ^ 2)
  let dLo := (-s.uHi + k * s.dLo) / m
  let dHi := -((-(-s.uLo + k * s.dHi)) / m)
  -- Force the four endpoints before the next kernel reduction.
  if uLo ≤ uHi ∧ dLo ≤ dHi then ⟨uLo, uHi, dLo, dHi⟩ else s

/-- Advance a pair of intervals by the indicated number of recurrence steps. -/
def walk : Nat → Nat → Box → Box
  | 0, _, s => s
  | fuel + 1, n, s => walk fuel (n + 1) (step n s)

def Contains (n : ℕ) (s : Box) : Prop :=
  s.uLo * denominator n ≤ numerator n ∧ numerator n ≤ s.uHi * denominator n ∧
  s.dLo * denominator n ≤ slope n ∧ slope n ≤ s.dHi * denominator n

theorem step_contains (n : ℕ) (s : Box) (hs : Contains n s) :
    Contains (n + 1) (step (n + 1) s) := by
  obtain ⟨huL, huH, hdL, hdH⟩ := hs
  let k : ℤ := (n : ℤ) + 1
  let v := k * (k + 2)
  let F := denominator n
  have hk : 0 < k := by positivity
  have hv : 0 ≤ v := by positivity
  have hF : 0 < F := by
    dsimp [F, denominator]
    positivity
  obtain ⟨hu, hd, hden⟩ := update n k rfl
  have hUL : (v * s.uLo + k * s.dLo) * F ≤ numerator (n + 1) := by
    rw [hu]
    change (v * s.uLo + k * s.dLo) * F ≤ v * numerator n + k * slope n
    simp only [add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left huL hv) (mul_le_mul_of_nonneg_left hdL hk.le)
  have hUH : numerator (n + 1) ≤ (v * s.uHi + k * s.dHi) * F := by
    rw [hu]
    change v * numerator n + k * slope n ≤ (v * s.uHi + k * s.dHi) * F
    simp only [add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left huH hv) (mul_le_mul_of_nonneg_left hdH hk.le)
  have hDL : (-s.uHi + k * s.dLo) * F ≤ -numerator n + k * slope n := by
    simp only [add_mul, neg_mul, mul_assoc]
    exact add_le_add (neg_le_neg huH) (mul_le_mul_of_nonneg_left hdL hk.le)
  have hDH : -numerator n + k * slope n ≤ (-s.uLo + k * s.dHi) * F := by
    simp only [add_mul, neg_mul, mul_assoc]
    exact add_le_add (neg_le_neg huL) (mul_le_mul_of_nonneg_left hdH hk.le)
  obtain ⟨UL, UH⟩ := rounded (den := (k + 1) ^ 2) (by positivity) hF.le hUL hUH
  obtain ⟨DL, DH⟩ := rounded (den := k + 1) (by positivity) hF.le hDL hDH
  have hDL' := mul_le_mul_of_nonneg_left DL (show 0 ≤ k + 1 by positivity)
  have hDH' := mul_le_mul_of_nonneg_left DH (show 0 ≤ k + 1 by positivity)
  rw [← hd] at hDL' hDH'
  have hmul (x : ℤ) : (k + 1) * (x * ((k + 1) * F)) = x * ((k + 1) ^ 2 * F) := by ring
  rw [hmul] at hDL' hDH'
  have hscale : 0 < (k + 1) ^ 2 * F := by positivity
  have huOrder := le_of_mul_le_mul_right (UL.trans UH) hscale
  have hdOrder := le_of_mul_le_mul_right (hDL'.trans hDH') hscale
  have hstep : step (n + 1) s =
      ⟨(v * s.uLo + k * s.dLo) / (k + 1)^2, -((-(v * s.uHi + k * s.dHi)) / (k + 1)^2),
        (-s.uHi + k * s.dLo) / (k + 1), -((-(-s.uLo + k * s.dHi)) / (k + 1))⟩ := by
    change (if _ then _ else _) = _
    exact if_pos ⟨huOrder, hdOrder⟩
  unfold Contains
  rw [hstep, hden]
  exact ⟨UL, UH, hDL', hDH'⟩

theorem walk_contains (fuel n : ℕ) (s : Box) (hs : Contains n s) :
    Contains (n + fuel) (walk fuel (n + 1) s) := by
  induction fuel generalizing n s with
  | zero => simpa [walk] using hs
  | succ fuel ih =>
    rw [walk, show n + (fuel + 1) = n + 1 + fuel by omega]
    exact ih (n + 1) _ (step_contains n s hs)

private theorem checked_block (n count : ℕ) (s t : Box) (hs : Contains n s)
    (h : walk count (n + 1) s = t) : Contains (n + count) t :=
  h ▸ walk_contains count n s hs

private theorem contains_initial : Contains 0 initial := by
  norm_num [Contains, initial, denominator, numerator, slope, a]

open Lean Elab Tactic in
private def intLiteral (i : Int) : TacticM Term := do
  match i with
  | .ofNat n => return quote n
  | .negSucc n => `(-$(quote (n+1)))

open Lean Elab Tactic in
private def boxLiteral (s : Box) : TacticM Term := do
  `(Box.mk $(← intLiteral s.uLo) $(← intLiteral s.uHi)
      $(← intLiteral s.dLo) $(← intLiteral s.dHi))

-- Generate interval endpoints, then ask the kernel to check each block of steps.
open Lean Elab Tactic in
elab "check_intervals " stop:num : tactic => do
  let target := stop.getNat
  let mut n := 0
  let mut s := initial
  let checkpoint := mkIdent `checkpoint
  evalTactic (← `(tactic| have $checkpoint := contains_initial))
  for _ in [:((target + 999) / 1000)] do
    let count := min 1000 (target - n)
    let t := walk count (n + 1) s
    let boxS ← boxLiteral s
    let boxT ← boxLiteral t
    evalTactic (← `(tactic|
      have $checkpoint : Contains $(quote (n + count)) $boxT :=
        checked_block $(quote n) $(quote count) $boxS $boxT $checkpoint (by decide +kernel)))
    n := n + count
    s := t
  evalTactic (← `(tactic| exact $checkpoint))

private theorem denominator_pos (n : ℕ) : 0 < denominator n := by
  unfold denominator
  positivity

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem final_bounds :
    Contains 81934 ⟨431019201980, 431019440615, 52953934941924823, 52953934942084226⟩ := by
  check_intervals 81934

/-- The term at index $81935$ is strictly positive. -/
theorem a_81935_pos : 0 < a 81935 := by
  have h := final_bounds.1
  change 431019201980 * denominator 81934 ≤ (2 : ℤ)^64 * a 81935 at h
  have hpos := (mul_pos (by decide : (0 : ℤ) < 431019201980) (denominator_pos 81934)).trans_le h
  exact pos_of_mul_pos_right hpos (by decide)

/-- The term at $81935$ contradicts part (ii) of Sun's sign conjecture. -/
theorem conjecture_2_verified :
    ¬ ∀ n : ℕ, (a n < 0 ↔ (1 < n ∧ n < 58) ∨ 2177 < n) := by
  intro h
  exact (not_lt_of_ge a_81935_pos.le) ((h 81935).2 (Or.inr (by decide)))

end OeisA217703.SignCertificate
