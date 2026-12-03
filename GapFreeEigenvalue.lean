/-
  GapFreeEigenvalue.lean

  Self-contained Lean 4 (v4.36.0 core, zero external imports) formalization of the
  algebraic, matrix-theoretic, and spectral-separation core resolving:
  - Problem 3.9 (`problem:gapfreelambda`) from arXiv:2602.05394 ("Linear Systems
    and Eigenvalue Problems: Open Questions from a Simons Workshop", Section 3.5),
    and
  - The rightmost-eigenvalue variant from the Remarks of Section 3.5.

  Standard axioms only: [propext, Classical.choice, Quot.sound].
-/

class OrderedField (R : Type) extends Add R, Sub R, Mul R, Neg R, Div R, LE R, LT R, Zero R, One R where
  inv : R → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  div_eq_mul_inv : ∀ a b : R, a / b = a * inv b
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  zero_ne_one : (0 : R) ≠ 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : R, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ a b c : R, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : R, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ (a ≤ b ∧ ¬ (b ≤ a))

namespace OrderedField

def natCast {R : Type} [OrderedField R] : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 2 => natCast (n + 1) + 1

instance {R : Type} [OrderedField R] (n : Nat) : OfNat R (n + 2) := ⟨natCast (n + 2)⟩

section BasicLemmas
variable {R : Type} [OrderedField R]

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : R) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_right_neg (a : R) : a + (-a) = 0 := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem zero_mul (a : R) : (0 : R) * a = 0 := by
  have h : (0 : R) * a + 0 * a = 0 * a + 0 := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : R) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = a * b + -(a * b) := by
    rw [← right_distrib, add_right_neg, zero_mul, add_right_neg]
  exact add_left_cancel h

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : R) : -(-a) = a := by
  have h : (-a) + -(-a) = (-a) + a := by
    rw [add_right_neg, add_left_neg]
  exact add_left_cancel h

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + -(a + b) = (a + b) + ((-a) + (-b)) := by
    rw [add_right_neg, add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a),
        add_assoc (-a) b (-b), add_right_neg, add_zero, add_right_neg]
  exact add_left_cancel h

theorem neg_zero : -(0 : R) = 0 := by
  have h : (0 : R) + -(0 : R) = 0 + 0 := by
    rw [add_right_neg, add_zero]
  exact add_left_cancel h

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_right_neg]

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans _ _ _ (add_le_add_right h1 c) (add_le_add_left c d b h2)

theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_right h (-a)
  rw [add_right_neg, ← sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right h a
  rw [zero_add, sub_add_cancel] at h1
  exact h1

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := sub_nonneg_of_le h
  rw [sub_eq_add_neg, add_comm] at h1
  have h2 := add_le_add_right h1 (-b)
  rw [zero_add, add_assoc, add_right_neg, add_zero] at h2
  exact h2

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := neg_le_neg h
  rw [neg_zero] at h1
  exact h1

theorem sub_le_sub_left {a b : R} (h : a ≤ b) (c : R) : c - b ≤ c - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_left (-b) (-a) c (neg_le_neg h)

theorem sub_le_sub_right {a b : R} (h : a ≤ b) (c : R) : a - c ≤ b - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_right h (-c)

theorem sub_le_sub {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  le_trans _ _ _ (sub_le_sub_right h1 c) (sub_le_sub_left h2 b)

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg c (b - a) hc (sub_nonneg_of_le h)
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg] at h1
  exact le_of_sub_nonneg h1

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans _ _ _ (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg a a h h
  · have hneg : 0 ≤ -a := neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-a) * (-a) := mul_nonneg (-a) (-a) hneg hneg
    rw [neg_mul_neg] at hmul
    exact hmul

theorem zero_le_one : (0 : R) ≤ 1 := by
  have h := sq_nonneg (1 : R)
  rw [mul_one] at h
  exact h

theorem zero_lt_one : (0 : R) < 1 := by
  rw [lt_iff_le_not_le]
  refine ⟨zero_le_one, ?_⟩
  intro h
  exact zero_ne_one (le_antisymm _ _ zero_le_one h)

theorem natCast_nonneg (n : Nat) : (0 : R) ≤ natCast n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    cases k with
    | zero => exact zero_le_one
    | succ m =>
      change (0 : R) ≤ natCast (m + 1) + 1
      rw [← add_zero (0 : R)]
      exact add_le_add ih zero_le_one

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  refine ⟨le_trans _ _ _ h1 h2.1, ?_⟩
  intro hca
  exact h2.2 (le_trans _ _ _ hca h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at h1 ⊢
  refine ⟨le_trans _ _ _ h1.1 h2, ?_⟩
  intro hca
  exact h1.2 (le_trans _ _ _ h2 hca)

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := (lt_iff_le_not_le a b).mp h |>.1

theorem ne_of_gt {a b : R} (h : a < b) : b ≠ a := by
  intro heq
  rw [heq] at h
  exact ((lt_iff_le_not_le a a).mp h).2 (le_refl a)

theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  rw [lt_iff_le_not_le] at ha hb ⊢
  refine ⟨by rw [← add_zero (0 : R)]; exact add_le_add ha.1 hb.1, ?_⟩
  intro h
  have hle : a ≤ 0 := by
    have h3 : a + 0 ≤ a + b := add_le_add_left 0 b a hb.1
    rw [add_zero] at h3
    exact le_trans _ _ _ h3 h
  exact ha.2 hle

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ha' := (lt_iff_le_not_le 0 a).mp ha
  have hb' := (lt_iff_le_not_le 0 b).mp hb
  rw [lt_iff_le_not_le]
  refine ⟨mul_nonneg a b ha'.1 hb'.1, ?_⟩
  intro h
  have hle : a * b = 0 := le_antisymm _ _ h (mul_nonneg a b ha'.1 hb'.1)
  have hinv := mul_inv_cancel b (ne_of_gt hb)
  have h1 : (a * b) * inv b = 0 * inv b := congrArg (· * inv b) hle
  rw [mul_assoc, hinv, mul_one, zero_mul] at h1
  rw [h1] at ha'
  exact ha'.2 (le_refl 0)

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  rcases le_total (inv a) 0 with h | h
  · have hmul : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left h (le_of_lt ha)
    rw [mul_inv_cancel a (ne_of_gt ha), mul_zero] at hmul
    exact False.elim ((lt_iff_le_not_le (0 : R) 1).mp zero_lt_one |>.2 hmul)
  · rw [lt_iff_le_not_le]
    refine ⟨h, ?_⟩
    intro h0
    have heq : inv a = 0 := le_antisymm _ _ h0 h
    have h1 := mul_inv_cancel a (ne_of_gt ha)
    rw [heq, mul_zero] at h1
    exact zero_ne_one h1

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [div_eq_mul_inv]
  exact mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg a (inv b) ha (le_of_lt (inv_pos hb))

theorem sq_le_sq_of_nonneg {a b : R} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  mul_le_mul h h ha (le_trans _ _ _ ha h)

theorem le_of_sq_le_sq {a b : R} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  rcases le_total a b with hab | hba
  · exact hab
  · rcases le_total 0 a with ha | ha
    · have hsq : b * b ≤ a * a := mul_le_mul hba hba hb ha
      have heq : a * a = b * b := le_antisymm _ _ h hsq
      have hdiff : (a - b) * (a + b) = 0 := by
        rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib,
            neg_mul, neg_mul, mul_comm b a]
        rw [add_assoc (a * a) (a * b) (-(a * b) + -(b * b))]
        rw [← add_assoc (a * b) (-(a * b)) (-(b * b)), add_right_neg, zero_add]
        rw [← sub_eq_add_neg, heq, sub_self]
      rcases Classical.em (a + b = 0) with heq0 | hne0
      · have ha0 : a ≤ 0 := by
          have h1 := add_le_add_left 0 b a hb
          rw [add_zero, heq0] at h1
          exact h1
        have hb0 : b ≤ 0 := by
          have h1 := add_le_add_right ha b
          rw [zero_add, heq0] at h1
          exact h1
        rw [le_antisymm _ _ ha0 ha, le_antisymm _ _ hb0 hb]
        exact le_refl 0
      · have h1 : (a - b) * (a + b) * inv (a + b) = 0 * inv (a + b) :=
          congrArg (· * inv (a + b)) hdiff
        rw [mul_assoc, mul_inv_cancel (a + b) hne0, mul_one, zero_mul] at h1
        have hab_eq : a = b := by
          have h2 := congrArg (· + b) h1
          rw [sub_add_cancel, zero_add] at h2
          exact h2
        rw [hab_eq]
        exact le_refl b
    · exact le_trans _ _ _ ha hb

end BasicLemmas
end OrderedField

-- ============================================================
-- Part 2: Complex Numbers over an Ordered Field and NormSq
-- ============================================================

section ACInstances
variable {R : Type} [OrderedField R]
instance : Std.Associative (α := R) (· + ·) := ⟨OrderedField.add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨OrderedField.add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨OrderedField.mul_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨OrderedField.mul_comm⟩
end ACInstances

structure Cx (R : Type) where
  re : R
  im : R

namespace Cx

section Ops
variable {R : Type} [OrderedField R]

open OrderedField

def zero : Cx R := ⟨0, 0⟩
def one : Cx R := ⟨1, 0⟩
def add (z w : Cx R) : Cx R := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : Cx R) : Cx R := ⟨-z.re, -z.im⟩
def sub (z w : Cx R) : Cx R := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : Cx R) : Cx R := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def smul (s : R) (z : Cx R) : Cx R := ⟨s * z.re, s * z.im⟩
def conj (z : Cx R) : Cx R := ⟨z.re, -z.im⟩
def normSq (z : Cx R) : R := z.re * z.re + z.im * z.im

instance : Zero (Cx R) := ⟨zero⟩
instance : One (Cx R) := ⟨one⟩
instance : Add (Cx R) := ⟨add⟩
instance : Neg (Cx R) := ⟨neg⟩
instance : Sub (Cx R) := ⟨sub⟩
instance : Mul (Cx R) := ⟨mul⟩

def pow (z : Cx R) : Nat → Cx R
  | 0 => 1
  | k + 1 => pow z k * z

theorem normSq_nonneg (z : Cx R) : 0 ≤ normSq z := by
  unfold normSq
  rw [← add_zero (0 : R)]
  exact add_le_add (sq_nonneg z.re) (sq_nonneg z.im)

theorem normSq_zero : normSq (0 : Cx R) = 0 := by
  change (0 : R) * 0 + 0 * 0 = 0
  rw [zero_mul, add_zero]

theorem normSq_one : normSq (1 : Cx R) = 1 := by
  change (1 : R) * 1 + 0 * 0 = 1
  rw [mul_one, zero_mul, add_zero]

theorem normSq_smul (s : R) (z : Cx R) : normSq (smul s z) = (s * s) * normSq z := by
  unfold normSq smul
  dsimp only
  have h1 : (s * z.re) * (s * z.re) = (s * s) * (z.re * z.re) := by ac_rfl
  have h2 : (s * z.im) * (s * z.im) = (s * s) * (z.im * z.im) := by ac_rfl
  rw [h1, h2, ← left_distrib]

theorem normSq_mul (z w : Cx R) : normSq (z * w) = normSq z * normSq w := by
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  have h1 : ∀ a b : R, (a - b) * (a - b) = a * a + -(a * b + a * b) + b * b := by
    intro a b
    rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib,
        neg_mul_neg, neg_mul, mul_neg, mul_comm b a, neg_add]
    ac_rfl
  have h2 : ∀ a b : R, (a + b) * (a + b) = a * a + (a * b + a * b) + b * b := by
    intro a b
    rw [right_distrib, left_distrib, left_distrib, mul_comm b a]
    ac_rfl
  rw [h1, h2]
  have hcross : z.re * w.re * (z.im * w.im) = z.re * w.im * (z.im * w.re) := by ac_rfl
  rw [hcross]
  let c := z.re * w.im * (z.im * w.re) + z.re * w.im * (z.im * w.re)
  have h0 : -c + c = 0 := add_left_neg c
  have ha : (z.re * w.re * (z.re * w.re) + -c + z.im * w.im * (z.im * w.im)) +
            (z.re * w.im * (z.re * w.im) + c + z.im * w.re * (z.im * w.re)) =
            (-c + c) + (z.re * w.re * (z.re * w.re) + z.re * w.im * (z.re * w.im) +
            (z.im * w.re * (z.im * w.re) + z.im * w.im * (z.im * w.im))) := by ac_rfl
  change (z.re * w.re * (z.re * w.re) + -c + z.im * w.im * (z.im * w.im)) +
         (z.re * w.im * (z.re * w.im) + c + z.im * w.re * (z.im * w.re)) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  rw [ha, h0, zero_add, left_distrib, right_distrib, right_distrib]
  ac_rfl

theorem parallelogram (z w : Cx R) :
    normSq (z + w) + normSq (z - w) = 2 * normSq z + 2 * normSq w := by
  change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) +
         ((z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im)) =
         2 * (z.re * z.re + z.im * z.im) + 2 * (w.re * w.re + w.im * w.im)
  have h1d : ∀ a b : R, (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a) + 2 * (b * b) := by
    intro a b
    have h2 : (2 : R) = 1 + 1 := rfl
    have two_mul : ∀ x : R, 2 * x = x + x := by intro x; rw [h2, right_distrib, one_mul]
    rw [two_mul (a * a), two_mul (b * b)]
    rw [right_distrib, left_distrib, left_distrib, mul_comm b a]
    rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib,
        neg_mul_neg, neg_mul, mul_neg, mul_comm b a]
    have ha : (a * a + a * b + (a * b + b * b)) + (a * a + -(a * b) + (-(a * b) + b * b)) =
              (a * b + -(a * b)) + (a * b + -(a * b)) + (a * a + a * a + (b * b + b * b)) := by ac_rfl
    rw [ha, add_right_neg, zero_add, zero_add]
  have hx := h1d z.re w.re
  have hy := h1d z.im w.im
  have hl : (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) +
            ((z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im)) =
            ((z.re + w.re) * (z.re + w.re) + (z.re - w.re) * (z.re - w.re)) +
            ((z.im + w.im) * (z.im + w.im) + (z.im - w.im) * (z.im - w.im)) := by ac_rfl
  rw [hl, hx, hy, left_distrib, left_distrib]
  ac_rfl

theorem cauchy_schwarz_2d (a b c d : R) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have h := normSq_mul (⟨a, -b⟩ : Cx R) ⟨c, d⟩
  have h1 : (⟨a, -b⟩ * ⟨c, d⟩ : Cx R).re = a * c + b * d := by
    change a * c - (-b) * d = a * c + b * d
    rw [neg_mul, sub_eq_add_neg, neg_neg]
  have h2 : normSq (⟨a, -b⟩ : Cx R) = a * a + b * b := by
    change a * a + (-b) * (-b) = a * a + b * b
    rw [neg_mul_neg]
  have h3 : normSq (⟨c, d⟩ : Cx R) = c * c + d * d := rfl
  have h4 : normSq (⟨a, -b⟩ * ⟨c, d⟩ : Cx R) =
      (a * c + b * d) * (a * c + b * d) + (a * d + (-b) * c) * (a * d + (-b) * c) := by
    unfold normSq
    rw [h1]
    rfl
  rw [h4, h2, h3] at h
  have hle := add_le_add_left 0 ((a * d + (-b) * c) * (a * d + (-b) * c))
    ((a * c + b * d) * (a * c + b * d)) (sq_nonneg _)
  rw [add_zero, h] at hle
  exact hle

theorem triangle_sq (u v : Cx R) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : normSq u ≤ a * a) (hv : normSq v ≤ b * b) :
    normSq (u + v) ≤ (a + b) * (a + b) := by
  have hdot : (u.re * v.re + u.im * v.im) * (u.re * v.re + u.im * v.im) ≤ (a * b) * (a * b) := by
    have hcs := cauchy_schwarz_2d u.re u.im v.re v.im
    have hmul : normSq u * normSq v ≤ (a * a) * (b * b) :=
      mul_le_mul hu hv (normSq_nonneg v) (sq_nonneg a)
    have hswap : (a * a) * (b * b) = (a * b) * (a * b) := by ac_rfl
    rw [hswap] at hmul
    exact le_trans _ _ _ hcs hmul
  have hdot_le : u.re * v.re + u.im * v.im ≤ a * b :=
    le_of_sq_le_sq (mul_nonneg a b ha hb) hdot
  have hs : ∀ p q : R, (p + q) * (p + q) = p * p + q * q + (p * q + p * q) := by
    intro p q; rw [right_distrib, left_distrib, left_distrib, mul_comm q p]; ac_rfl
  have hexp : normSq (u + v) =
      normSq u + normSq v + ((u.re * v.re + u.im * v.im) + (u.re * v.re + u.im * v.im)) := by
    change (u.re + v.re) * (u.re + v.re) + (u.im + v.im) * (u.im + v.im) =
           (u.re * u.re + u.im * u.im) + (v.re * v.re + v.im * v.im) +
           ((u.re * v.re + u.im * v.im) + (u.re * v.re + u.im * v.im))
    rw [hs u.re v.re, hs u.im v.im]
    ac_rfl
  rw [hexp, hs a b]
  exact add_le_add (add_le_add hu hv) (add_le_add hdot_le hdot_le)

theorem normSq_neg (z : Cx R) : normSq (-z) = normSq z := by
  change (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
  rw [neg_mul_neg, neg_mul_neg]

theorem sub_eq_add_neg_cx (u v : Cx R) : u - v = u + (-v) := by
  change (⟨u.re - v.re, u.im - v.im⟩ : Cx R) = ⟨u.re + -v.re, u.im + -v.im⟩
  rw [sub_eq_add_neg, sub_eq_add_neg]

theorem triangle_sub_sq (u v : Cx R) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : normSq u ≤ a * a) (hv : normSq v ≤ b * b) :
    normSq (u - v) ≤ (a + b) * (a + b) := by
  rw [sub_eq_add_neg_cx]
  have hvn : normSq (-v) ≤ b * b := by rw [normSq_neg]; exact hv
  exact triangle_sq u (-v) ha hb hu hvn

theorem sub_add_cancel_cx (u v : Cx R) : (u - v) + v = u := by
  change (⟨(u.re - v.re) + v.re, (u.im - v.im) + v.im⟩ : Cx R) = ⟨u.re, u.im⟩
  rw [sub_add_cancel, sub_add_cancel]

private theorem sq_eq_zero_imp {a : R} (h : a * a ≤ 0) : a = 0 := by
  have heq : a * a = 0 := le_antisymm _ _ h (sq_nonneg a)
  rcases Classical.em (a = 0) with ha | ha
  · exact ha
  · have h1 : (a * a) * inv a = 0 * inv a := congrArg (· * inv a) heq
    rw [mul_assoc, mul_inv_cancel a ha, mul_one, zero_mul] at h1
    exact h1

theorem normSq_eq_zero_imp {z : Cx R} (h : normSq z ≤ 0) : z = 0 := by
  have h1 : z.re * z.re ≤ 0 := by
    have hle := add_le_add_left 0 (z.im * z.im) (z.re * z.re) (sq_nonneg z.im)
    rw [add_zero] at hle
    exact le_trans _ _ _ hle h
  have h2 : z.im * z.im ≤ 0 := by
    have hle := add_le_add_right (sq_nonneg z.re) (z.im * z.im)
    rw [zero_add] at hle
    exact le_trans _ _ _ hle h
  have hre : z.re = 0 := sq_eq_zero_imp h1
  have him : z.im = 0 := sq_eq_zero_imp h2
  cases z
  change (⟨_, _⟩ : Cx R) = ⟨0, 0⟩
  dsimp only at hre him
  rw [hre, him]

private theorem lt_add_lt {x1 y1 x2 y2 : R} (hx : x1 < y1) (hy : x2 < y2) : x1 + x2 < y1 + y2 := by
  rw [lt_iff_le_not_le]
  refine ⟨add_le_add (le_of_lt hx) (le_of_lt hy), ?_⟩
  intro hrev
  have h1 : y1 + x2 ≤ x1 + x2 :=
    le_trans _ _ _ (add_le_add_left x2 y2 y1 (le_of_lt hy)) hrev
  have h2 := add_le_add_right h1 (-x2)
  rw [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at h2
  exact ((lt_iff_le_not_le _ _).mp hx).2 h2

theorem rev_triangle_sq (u v : Cx R) {a b : R} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (hu : a * a ≤ normSq u) (hdiff : normSq (u - v) ≤ b * b) :
    (a - b) * (a - b) ≤ normSq v := by
  rcases Classical.em (b = 0) with hb0 | hbne
  · rw [hb0, mul_zero] at hdiff
    have hdz := normSq_eq_zero_imp hdiff
    have huv : u = v := by
      have hsub := sub_add_cancel_cx u v
      rw [hdz] at hsub
      change (⟨0 + v.re, 0 + v.im⟩ : Cx R) = u at hsub
      rw [zero_add, zero_add] at hsub
      exact hsub.symm
    rw [hb0, sub_eq_add_neg, neg_zero, add_zero, ← huv]
    exact hu
  · have hbpos : 0 < b := by
      rw [lt_iff_le_not_le]; refine ⟨hb, fun h => hbne (le_antisymm _ _ h hb)⟩
    rcases Classical.em ((a - b) * (a - b) ≤ normSq v) with hle | hnle
    · exact hle
    · exfalso
      have hv_lt : normSq v < (a - b) * (a - b) := by
        rw [lt_iff_le_not_le]
        refine ⟨?_, hnle⟩
        rcases le_total (normSq v) ((a - b) * (a - b)) with h1 | h2
        · exact h1
        · exact False.elim (hnle h2)
      let d := u - v
      have hvu : v + d = u := by
        change (⟨v.re + (u.re - v.re), v.im + (u.im - v.im)⟩ : Cx R) = ⟨u.re, u.im⟩
        rw [add_comm v.re, add_comm v.im, sub_add_cancel, sub_add_cancel]
      have hdot_lt : v.re * d.re + v.im * d.im < (a - b) * b := by
        rcases Classical.em ((a - b) * b ≤ v.re * d.re + v.im * d.im) with hge | hnge
        · exfalso
          have hab_nn : 0 ≤ (a - b) * b := mul_nonneg _ _ (sub_nonneg_of_le hba) hb
          have hsq_ge : ((a - b) * b) * ((a - b) * b) ≤ (v.re * d.re + v.im * d.im) * (v.re * d.re + v.im * d.im) :=
            sq_le_sq_of_nonneg hab_nn hge
          have hcs := cauchy_schwarz_2d v.re v.im d.re d.im
          have hb2_pos : 0 < b * b := mul_pos hbpos hbpos
          have hmul1 : normSq v * normSq d ≤ normSq v * (b * b) :=
            mul_le_mul_of_nonneg_left hdiff (normSq_nonneg v)
          have hmul2 : normSq v * (b * b) < ((a - b) * (a - b)) * (b * b) := by
            rw [lt_iff_le_not_le]
            refine ⟨mul_le_mul_of_nonneg_right (le_of_lt hv_lt) (le_of_lt hb2_pos), ?_⟩
            intro hrev
            have hinv := mul_le_mul_of_nonneg_right hrev (le_of_lt (inv_pos hb2_pos))
            rw [mul_assoc, mul_inv_cancel (b * b) (ne_of_gt hb2_pos), mul_one,
                mul_assoc, mul_inv_cancel (b * b) (ne_of_gt hb2_pos), mul_one] at hinv
            exact hnle hinv
          have hsw : ((a - b) * (a - b)) * (b * b) = ((a - b) * b) * ((a - b) * b) := by ac_rfl
          rw [hsw] at hmul2
          have hcontra := lt_of_le_of_lt (le_trans _ _ _ hsq_ge (le_trans _ _ _ hcs hmul1)) hmul2
          exact ((lt_iff_le_not_le _ _).mp hcontra).2 (le_refl _)
        · rw [lt_iff_le_not_le]
          refine ⟨?_, hnge⟩
          rcases le_total (v.re * d.re + v.im * d.im) ((a - b) * b) with h1 | h2
          · exact h1
          · exact False.elim (hnge h2)
      have hs : ∀ p q : R, (p + q) * (p + q) = p * p + q * q + (p * q + p * q) := by
        intro p q; rw [right_distrib, left_distrib, left_distrib, mul_comm q p]; ac_rfl
      have hexp : normSq u =
          normSq v + normSq d + ((v.re * d.re + v.im * d.im) + (v.re * d.re + v.im * d.im)) := by
        rw [← hvu]
        change (v.re + d.re) * (v.re + d.re) + (v.im + d.im) * (v.im + d.im) =
               (v.re * v.re + v.im * v.im) + (d.re * d.re + d.im * d.im) +
               ((v.re * d.re + v.im * d.im) + (v.re * d.re + v.im * d.im))
        rw [hs v.re d.re, hs v.im d.im]
        ac_rfl
      have hsum_lt : normSq v + normSq d < (a - b) * (a - b) + b * b := by
        rw [lt_iff_le_not_le]
        refine ⟨add_le_add (le_of_lt hv_lt) hdiff, ?_⟩
        intro hrev
        have h3 : (a - b) * (a - b) + b * b ≤ normSq v + b * b :=
          le_trans _ _ _ hrev (add_le_add_left (normSq d) (b * b) (normSq v) hdiff)
        have h4 := add_le_add_right h3 (-(b * b))
        rw [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at h4
        exact hnle h4
      have h2dot_lt := lt_add_lt hdot_lt hdot_lt
      have htot_lt : normSq u < a * a := by
        rw [hexp]
        have hlt_fin := lt_add_lt hsum_lt h2dot_lt
        rw [← hs (a - b) b, sub_add_cancel] at hlt_fin
        exact hlt_fin
      exact ((lt_iff_le_not_le _ _).mp htot_lt).2 hu

def rpow (x : R) : Nat → R
  | 0 => 1
  | k + 1 => rpow x k * x

theorem rpow_nonneg {x : R} (hx : 0 ≤ x) (k : Nat) : 0 ≤ rpow x k := by
  induction k with
  | zero => exact zero_le_one
  | succ m ih => exact mul_nonneg _ _ ih hx

theorem rpow_le_rpow {x y : R} (hx : 0 ≤ x) (h : x ≤ y) (k : Nat) : rpow x k ≤ rpow y k := by
  induction k with
  | zero => exact le_refl 1
  | succ m ih => exact mul_le_mul ih h hx (rpow_nonneg (le_trans _ _ _ hx h) m)

theorem normSq_pow (z : Cx R) (k : Nat) :
    normSq (pow z k) = rpow (normSq z) k := by
  induction k with
  | zero => exact normSq_one
  | succ m ih =>
    change normSq (pow z m * z) = rpow (normSq z) m * normSq z
    rw [normSq_mul, ih]

end Ops
end Cx

-- ============================================================
-- Part 3: Finite-Dimensional Matrices and Power-Iteration Bounds
-- ============================================================

section Matrices
variable {R : Type} [OrderedField R]

open OrderedField Cx

def finSum : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def cFinSum : (n : Nat) → (Fin n → Cx R) → Cx R
  | 0, _ => 0
  | n + 1, f => cFinSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_nonneg {n : Nat} {f : Fin n → R} (hf : ∀ i, 0 ≤ f i) : 0 ≤ finSum n f := by
  induction n with
  | zero => exact le_refl 0
  | succ m ih =>
    change 0 ≤ finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩
    rw [← add_zero (0 : R)]
    exact add_le_add (ih (fun i => hf i.castSucc)) (hf ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_le_finSum {n : Nat} {f g : Fin n → R} (hfg : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact le_refl 0
  | succ m ih =>
    change finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ ≤
           finSum m (fun i => g i.castSucc) + g ⟨m, Nat.lt_succ_self m⟩
    exact add_le_add (ih (fun i => hfg i.castSucc)) (hfg ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_mul_left (n : Nat) (c : R) (f : Fin n → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => change (0 : R) = c * 0; rw [mul_zero]
  | succ m ih =>
    change finSum m (fun i => c * f i.castSucc) + c * f ⟨m, Nat.lt_succ_self m⟩ =
           c * (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩)
    rw [ih (fun i => f i.castSucc), left_distrib]

theorem finSum_single_le {n : Nat} {f : Fin n → R} (hf : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ finSum n f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hlt | heq
    · have hj : j = (⟨j.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
      have h1 := ih (fun i => hf i.castSucc) ⟨j.val, hlt⟩
      have h2 := add_le_add_left 0 (f ⟨m, Nat.lt_succ_self m⟩) (finSum m (fun i => f i.castSucc))
        (hf ⟨m, Nat.lt_succ_self m⟩)
      rw [add_zero] at h2
      rw [hj]
      exact le_trans _ _ _ h1 h2
    · have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
      have h1 := add_le_add_right (finSum_nonneg (fun i => hf i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩)
      rw [zero_add] at h1
      rw [hj]
      exact h1

theorem cx_add_assoc (a b c : Cx R) : (a + b) + c = a + (b + c) := by
  change (⟨(a.re + b.re) + c.re, (a.im + b.im) + c.im⟩ : Cx R) =
         ⟨a.re + (b.re + c.re), a.im + (b.im + c.im)⟩
  rw [add_assoc, add_assoc]

theorem cx_add_comm (a b : Cx R) : a + b = b + a := by
  change (⟨a.re + b.re, a.im + b.im⟩ : Cx R) = ⟨b.re + a.re, b.im + a.im⟩
  rw [add_comm, add_comm a.im]

theorem cx_zero_add (a : Cx R) : 0 + a = a := by
  change (⟨0 + a.re, 0 + a.im⟩ : Cx R) = ⟨a.re, a.im⟩
  rw [zero_add, zero_add]

theorem cx_add_zero (a : Cx R) : a + 0 = a := by
  rw [cx_add_comm, cx_zero_add]

theorem cx_mul_comm (a b : Cx R) : a * b = b * a := by
  change (⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩ : Cx R) =
         ⟨b.re * a.re - b.im * a.im, b.re * a.im + b.im * a.re⟩
  rw [mul_comm a.re b.re, mul_comm a.im b.im, mul_comm a.re b.im, mul_comm a.im b.re, add_comm]

theorem cx_mul_zero (a : Cx R) : a * 0 = 0 := by
  change (⟨a.re * 0 - a.im * 0, a.re * 0 + a.im * 0⟩ : Cx R) = ⟨0, 0⟩
  rw [mul_zero, mul_zero, sub_self, add_zero]

theorem cx_zero_mul (a : Cx R) : 0 * a = 0 := by
  rw [cx_mul_comm, cx_mul_zero]

theorem cx_mul_one (a : Cx R) : a * 1 = a := by
  change (⟨a.re * 1 - a.im * 0, a.re * 0 + a.im * 1⟩ : Cx R) = ⟨a.re, a.im⟩
  rw [mul_one, mul_zero, mul_zero, mul_one, sub_eq_add_neg, neg_zero, add_zero, zero_add]

theorem cx_one_mul (a : Cx R) : 1 * a = a := by
  rw [cx_mul_comm, cx_mul_one]

theorem cx_left_distrib (a b c : Cx R) : a * (b + c) = a * b + a * c := by
  change (⟨a.re * (b.re + c.re) - a.im * (b.im + c.im),
           a.re * (b.im + c.im) + a.im * (b.re + c.re)⟩ : Cx R) =
         ⟨(a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im),
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)⟩
  rw [left_distrib, left_distrib, left_distrib, left_distrib]
  have hre : (a.re * b.re + a.re * c.re) - (a.im * b.im + a.im * c.im) =
             (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]; ac_rfl
  have him : (a.re * b.im + a.re * c.im) + (a.im * b.re + a.im * c.re) =
             (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re) := by ac_rfl
  rw [hre, him]

theorem cx_right_distrib (a b c : Cx R) : (a + b) * c = a * c + b * c := by
  rw [cx_mul_comm, cx_left_distrib, cx_mul_comm c a, cx_mul_comm c b]

theorem cx_mul_assoc (a b c : Cx R) : (a * b) * c = a * (b * c) := by
  change (⟨(a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im,
           (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re⟩ : Cx R) =
         ⟨a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re),
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)⟩
  have hsub_mul : ∀ x y z : R, (x - y) * z = x * z - y * z := by
    intro x y z; rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]
  have hmul_sub : ∀ x y z : R, x * (y - z) = x * y - x * z := by
    intro x y z; rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]
  rw [hsub_mul, hsub_mul, right_distrib, right_distrib, hmul_sub, hmul_sub, left_distrib, left_distrib]
  have hre : (a.re * b.re * c.re - a.im * b.im * c.re) - (a.re * b.im * c.im + a.im * b.re * c.im) =
             (a.re * (b.re * c.re) - a.re * (b.im * c.im)) - (a.im * (b.re * c.im) + a.im * (b.im * c.re)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add]
    ac_rfl
  have him : (a.re * b.re * c.im - a.im * b.im * c.im) + (a.re * b.im * c.re + a.im * b.re * c.re) =
             (a.re * (b.re * c.im) + a.re * (b.im * c.re)) + (a.im * (b.re * c.re) - a.im * (b.im * c.im)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    ac_rfl
  rw [hre, him]

theorem cFinSum_add (n : Nat) (f g : Fin n → Cx R) :
    cFinSum n (fun i => f i + g i) = cFinSum n f + cFinSum n g := by
  induction n with
  | zero => exact (cx_zero_add 0).symm
  | succ m ih =>
    change cFinSum m (fun i => f i.castSucc + g i.castSucc) +
           (f ⟨m, Nat.lt_succ_self m⟩ + g ⟨m, Nat.lt_succ_self m⟩) =
           (cFinSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) +
           (cFinSum m (fun i => g i.castSucc) + g ⟨m, Nat.lt_succ_self m⟩)
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [cx_add_assoc, cx_add_assoc]
    congr 1
    rw [← cx_add_assoc, cx_add_comm (f ⟨m, Nat.lt_succ_self m⟩), cx_add_assoc, cx_add_assoc]
    congr 1
    exact cx_add_comm _ _

theorem cFinSum_mul_left (n : Nat) (c : Cx R) (f : Fin n → Cx R) :
    cFinSum n (fun i => c * f i) = c * cFinSum n f := by
  induction n with
  | zero => exact (cx_mul_zero c).symm
  | succ m ih =>
    change cFinSum m (fun i => c * f i.castSucc) + c * f ⟨m, Nat.lt_succ_self m⟩ =
           c * (cFinSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩)
    rw [ih (fun i => f i.castSucc), cx_left_distrib]

theorem cFinSum_mul_right (n : Nat) (f : Fin n → Cx R) (c : Cx R) :
    cFinSum n (fun i => f i * c) = cFinSum n f * c := by
  induction n with
  | zero => exact (cx_zero_mul c).symm
  | succ m ih =>
    change cFinSum m (fun i => f i.castSucc * c) + f ⟨m, Nat.lt_succ_self m⟩ * c =
           (cFinSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) * c
    rw [ih (fun i => f i.castSucc), cx_right_distrib]

theorem cFinSum_zero (n : Nat) : cFinSum n (fun _ => (0 : Cx R)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => change cFinSum m (fun _ => (0 : Cx R)) + 0 = 0; rw [ih, cx_add_zero]

theorem cFinSum_swap (n m : Nat) (F : Fin n → Fin m → Cx R) :
    cFinSum n (fun i => cFinSum m (fun j => F i j)) =
    cFinSum m (fun j => cFinSum n (fun i => F i j)) := by
  induction n with
  | zero =>
    change (0 : Cx R) = cFinSum m (fun _ => (0 : Cx R))
    exact (cFinSum_zero m).symm
  | succ k ih =>
    change cFinSum k (fun i => cFinSum m (fun j => F i.castSucc j)) +
           cFinSum m (fun j => F ⟨k, Nat.lt_succ_self k⟩ j) =
           cFinSum m (fun j => cFinSum k (fun i => F i.castSucc j) + F ⟨k, Nat.lt_succ_self k⟩ j)
    rw [ih (fun i j => F i.castSucc j), cFinSum_add]

theorem cFinSum_delta (n : Nat) (j : Fin n) (x : Cx R) :
    cFinSum n (fun k => if k = j then x else 0) = x := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    change cFinSum m (fun i => if i.castSucc = j then x else 0) +
           (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j then x else 0) = x
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hlt | heq
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := by
        intro h; exact Nat.ne_of_gt hlt (congrArg Fin.val h)
      have hite : (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j then x else 0) = 0 := by
        split
        · contradiction
        · rfl
      rw [hite, cx_add_zero]
      have hfun : (fun i : Fin m => if i.castSucc = j then x else 0) =
                  (fun i : Fin m => if i = ⟨j.val, hlt⟩ then x else 0) := by
        funext i
        split <;> split
        · rfl
        · next h1 h2 => exact False.elim (h2 (Fin.ext (congrArg (Fin.val (n := m + 1)) h1)))
        · next h1 h2 => exact False.elim (h1 (Fin.ext (congrArg (Fin.val (n := m)) h2)))
        · rfl
      rw [hfun]
      exact ih ⟨j.val, hlt⟩
    · have hj : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j := Fin.ext heq.symm
      have hite : (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j then x else 0) = x := by
        split
        · rfl
        · contradiction
      rw [hite]
      have hfun : (fun i : Fin m => if i.castSucc = j then x else 0) = (fun _ => 0) := by
        funext i
        have hne : i.castSucc ≠ j := by
          intro h; have hv : (i.castSucc : Fin (m + 1)).val = j.val := congrArg Fin.val h
          change i.val = j.val at hv
          rw [heq] at hv
          exact Nat.ne_of_lt i.isLt hv
        split
        · contradiction
        · rfl
      rw [hfun, cFinSum_zero, cx_zero_add]

theorem cFinSum_cauchy_schwarz (n : Nat) (a b : Fin n → Cx R) :
    normSq (cFinSum n (fun i => a i * b i)) ≤
    finSum n (fun i => normSq (a i)) * finSum n (fun i => normSq (b i)) := by
  induction n with
  | zero =>
    change normSq (0 : Cx R) ≤ 0 * 0
    rw [normSq_zero, zero_mul]
    exact le_refl 0
  | succ m ih =>
    let S := cFinSum m (fun i => a i.castSucc * b i.castSucc)
    let t := a ⟨m, Nat.lt_succ_self m⟩ * b ⟨m, Nat.lt_succ_self m⟩
    let A := finSum m (fun i => normSq (a i.castSucc))
    let B := finSum m (fun i => normSq (b i.castSucc))
    let al := normSq (a ⟨m, Nat.lt_succ_self m⟩)
    let be := normSq (b ⟨m, Nat.lt_succ_self m⟩)
    change normSq (S + t) ≤ (A + al) * (B + be)
    have hS : normSq S ≤ A * B := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
    have ht : normSq t = al * be := normSq_mul _ _
    have hA : 0 ≤ A := finSum_nonneg (fun i => normSq_nonneg _)
    have hB : 0 ≤ B := finSum_nonneg (fun i => normSq_nonneg _)
    have hal : 0 ≤ al := normSq_nonneg _
    have hbe : 0 ≤ be := normSq_nonneg _
    have h2dot : (S.re * t.re + S.im * t.im) + (S.re * t.re + S.im * t.im) ≤ A * be + al * B := by
      let u := S.re * t.re + S.im * t.im
      let two_u := u + u
      have hsq : two_u * two_u ≤ (A * be + al * B) * (A * be + al * B) := by
        have t4 : ∀ x : R, (4 : R) * x = x + x + (x + x) := by
          intro x
          change ((1 + 1 + 1) + 1 : R) * x = x + x + (x + x)
          rw [right_distrib, right_distrib, right_distrib, one_mul]
          ac_rfl
        have h4u : two_u * two_u = 4 * (u * u) := by
          rw [t4 (u * u)]
          change (u + u) * (u + u) = u * u + u * u + (u * u + u * u)
          rw [right_distrib, left_distrib, left_distrib]
        have hcs := cauchy_schwarz_2d S.re S.im t.re t.im
        have hmul : normSq S * normSq t ≤ (A * B) * (al * be) :=
          mul_le_mul hS (by rw [ht]; exact le_refl _) (normSq_nonneg t) (mul_nonneg _ _ hA hB)
        have h4cs : 4 * (u * u) ≤ 4 * ((A * be) * (al * B)) := by
          have h4nn : (0 : R) ≤ 4 := natCast_nonneg 4
          have hsw : (A * B) * (al * be) = (A * be) * (al * B) := by ac_rfl
          rw [← hsw]
          exact mul_le_mul_of_nonneg_left (le_trans _ _ _ hcs hmul) h4nn
        have hdiff_sq : 4 * ((A * be) * (al * B)) ≤ (A * be + al * B) * (A * be + al * B) := by
          have hid : (A * be + al * B) * (A * be + al * B) =
                     4 * ((A * be) * (al * B)) + (A * be - al * B) * (A * be - al * B) := by
            rw [t4 ((A * be) * (al * B))]
            rw [right_distrib, left_distrib, left_distrib, mul_comm (al * B) (A * be)]
            rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib,
                neg_mul_neg, neg_mul, mul_neg, mul_comm (al * B) (A * be)]
            let p := A * be
            let q := al * B
            change (p * p + p * q + (p * q + q * q)) =
                   (p * q + p * q + (p * q + p * q)) + (p * p + -(p * q) + (-(p * q) + q * q))
            have hcancel : (p * q + p * q + (p * q + p * q)) + (p * p + -(p * q) + (-(p * q) + q * q)) =
                           ((p * q + -(p * q)) + (p * q + -(p * q))) + (p * p + p * q + (p * q + q * q)) := by
              ac_rfl
            rw [hcancel, add_right_neg, zero_add, zero_add]
          rw [hid]
          have hle := add_le_add_left 0 ((A * be - al * B) * (A * be - al * B)) (4 * (A * be * (al * B))) (sq_nonneg _)
          rw [add_zero] at hle
          exact hle
        rw [h4u]
        exact le_trans _ _ _ h4cs hdiff_sq
      have hrhs_nn : 0 ≤ A * be + al * B := by
        rw [← add_zero (0 : R)]
        exact add_le_add (mul_nonneg _ _ hA hbe) (mul_nonneg _ _ hal hB)
      exact le_of_sq_le_sq hrhs_nn hsq
    have hs : ∀ p q : R, (p + q) * (p + q) = p * p + q * q + (p * q + p * q) := by
      intro p q; rw [right_distrib, left_distrib, left_distrib, mul_comm q p]; ac_rfl
    have hexp : normSq (S + t) =
        normSq S + normSq t + ((S.re * t.re + S.im * t.im) + (S.re * t.re + S.im * t.im)) := by
      change (S.re + t.re) * (S.re + t.re) + (S.im + t.im) * (S.im + t.im) =
             (S.re * S.re + S.im * S.im) + (t.re * t.re + t.im * t.im) +
             ((S.re * t.re + S.im * t.im) + (S.re * t.re + S.im * t.im))
      rw [hs S.re t.re, hs S.im t.im]
      ac_rfl
    have hprod : (A + al) * (B + be) = (A * B + al * be) + (A * be + al * B) := by
      rw [right_distrib, left_distrib, left_distrib]
      ac_rfl
    rw [hexp, hprod, ht]
    exact add_le_add (add_le_add hS (le_refl (al * be))) h2dot

abbrev Mat (R : Type) (n : Nat) := Fin n → Fin n → Cx R
abbrev Vec (R : Type) (n : Nat) := Fin n → Cx R

def matVec {n : Nat} (A : Mat R n) (x : Vec R n) : Vec R n :=
  fun i => cFinSum n (fun j => A i j * x j)

def matMul {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => cFinSum n (fun k => A i k * B k j)

def idMat (n : Nat) : Mat R n :=
  fun i j => if i = j then 1 else 0

def diagMat {n : Nat} (d : Fin n → Cx R) : Mat R n :=
  fun i j => if i = j then d i else 0

def shiftMat {n : Nat} (A : Mat R n) (c : Cx R) : Mat R n :=
  fun i j => A i j + (if i = j then c else 0)

def matPow {n : Nat} (A : Mat R n) : Nat → Mat R n
  | 0 => idMat n
  | k + 1 => matMul (matPow A k) A

def vnormSq {n : Nat} (x : Vec R n) : R :=
  finSum n (fun i => normSq (x i))

theorem vnormSq_nonneg {n : Nat} (x : Vec R n) : 0 ≤ vnormSq x :=
  finSum_nonneg (fun i => normSq_nonneg (x i))

theorem matVec_id {n : Nat} (x : Vec R n) : matVec (idMat n) x = x := by
  funext i
  unfold matVec idMat
  have hfun : (fun j : Fin n => (if i = j then (1 : Cx R) else 0) * x j) =
              (fun j : Fin n => if j = i then x i else 0) := by
    funext j
    split <;> split
    · next h1 _ => rw [h1, cx_one_mul]
    · next h1 h2 => exact False.elim (h2 h1.symm)
    · next h1 h2 => exact False.elim (h1 h2.symm)
    · exact cx_zero_mul _
  rw [hfun, cFinSum_delta]

theorem matVec_matMul {n : Nat} (A B : Mat R n) (x : Vec R n) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  unfold matVec matMul
  have h1 : (fun j : Fin n => cFinSum n (fun k => A i k * B k j) * x j) =
            (fun j : Fin n => cFinSum n (fun k => (A i k * B k j) * x j)) := by
    funext j; exact (cFinSum_mul_right n _ _).symm
  rw [h1, cFinSum_swap]
  have h2 : (fun k : Fin n => cFinSum n (fun j => (A i k * B k j) * x j)) =
            (fun k : Fin n => A i k * cFinSum n (fun j => B k j * x j)) := by
    funext k
    have h3 : (fun j : Fin n => (A i k * B k j) * x j) =
              (fun j : Fin n => A i k * (B k j * x j)) := by
      funext j; exact cx_mul_assoc _ _ _
    rw [h3, cFinSum_mul_left]
  rw [h2]

theorem matVec_diag {n : Nat} (d : Fin n → Cx R) (x : Vec R n) :
    matVec (diagMat d) x = fun i => d i * x i := by
  funext i
  unfold matVec diagMat
  have hfun : (fun j : Fin n => (if i = j then d i else 0) * x j) =
              (fun j : Fin n => if j = i then d i * x i else 0) := by
    funext j
    split <;> split
    · next h1 _ => rw [h1]
    · next h1 h2 => exact False.elim (h2 h1.symm)
    · next h1 h2 => exact False.elim (h1 h2.symm)
    · exact cx_zero_mul _
  rw [hfun, cFinSum_delta]

theorem matVec_shift {n : Nat} (A : Mat R n) (c : Cx R) (x : Vec R n) :
    matVec (shiftMat A c) x = fun i => matVec A x i + c * x i := by
  funext i
  unfold matVec shiftMat
  have hfun : (fun j : Fin n => (A i j + (if i = j then c else 0)) * x j) =
              (fun j : Fin n => A i j * x j + (if j = i then c * x i else 0)) := by
    funext j
    rw [cx_right_distrib]
    congr 1
    split <;> split
    · next h1 _ => rw [h1]
    · next h1 h2 => exact False.elim (h2 h1.symm)
    · next h1 h2 => exact False.elim (h1 h2.symm)
    · exact cx_zero_mul _
  rw [hfun, cFinSum_add, cFinSum_delta]

theorem matVec_shift_diag {n : Nat} (A V Vinv : Mat R n) (eigs : Fin n → Cx R)
    (hA : A = matMul V (matMul (diagMat eigs) Vinv))
    (hVVinv : matMul V Vinv = idMat n)
    (c : Cx R) (x : Vec R n) :
    matVec (shiftMat A c) x = matVec V (fun j => (eigs j + c) * matVec Vinv x j) := by
  rw [matVec_shift, hA, matVec_matMul, matVec_matMul, matVec_diag]
  have hcx : matVec V (matVec Vinv x) = x := by
    rw [← matVec_matMul, hVVinv, matVec_id]
  have hid : (fun i => matVec V (fun k => eigs k * matVec Vinv x k) i + c * x i) =
             (fun i => matVec V (fun k => eigs k * matVec Vinv x k) i +
                       matVec V (fun k => c * matVec Vinv x k) i) := by
    funext i
    congr 1
    have hsc : matVec V (fun k => c * matVec Vinv x k) i = c * matVec V (matVec Vinv x) i := by
      unfold matVec
      rw [← cFinSum_mul_left]
      congr 1
      funext j
      rw [← cx_mul_assoc, cx_mul_comm (V i j) c, cx_mul_assoc]
    rw [hsc, hcx]
  rw [hid]
  funext i
  unfold matVec
  rw [← cFinSum_add]
  congr 1
  funext j
  dsimp only
  rw [← cx_left_distrib, cx_right_distrib]

theorem matPow_shift_diag {n : Nat} (A V Vinv : Mat R n) (eigs : Fin n → Cx R)
    (hA : A = matMul V (matMul (diagMat eigs) Vinv))
    (hVVinv : matMul V Vinv = idMat n)
    (hVinvV : matMul Vinv V = idMat n)
    (c : Cx R) (k : Nat) (u : Vec R n) :
    matVec (matPow (shiftMat A c) k) u =
    matVec V (fun j => Cx.pow (eigs j + c) k * matVec Vinv u j) := by
  induction k generalizing u with
  | zero =>
    change matVec (idMat n) u = matVec V (fun j => 1 * matVec Vinv u j)
    rw [matVec_id]
    have h1 : (fun j : Fin n => (1 : Cx R) * matVec Vinv u j) = matVec Vinv u := by
      funext j; exact cx_one_mul _
    rw [h1, ← matVec_matMul, hVVinv, matVec_id]
  | succ m ih =>
    change matVec (matMul (matPow (shiftMat A c) m) (shiftMat A c)) u = _
    rw [matVec_matMul, ih (matVec (shiftMat A c) u)]
    rw [matVec_shift_diag A V Vinv eigs hA hVVinv c u]
    have hcancel : matVec Vinv (matVec V (fun j => (eigs j + c) * matVec Vinv u j)) =
                   fun j => (eigs j + c) * matVec Vinv u j := by
      rw [← matVec_matMul, hVinvV, matVec_id]
    rw [hcancel]
    congr 1
    funext j
    change Cx.pow (eigs j + c) m * ((eigs j + c) * matVec Vinv u j) =
           (Cx.pow (eigs j + c) m * (eigs j + c)) * matVec Vinv u j
    exact (cx_mul_assoc _ _ _).symm

theorem power_iter_upper {n : Nat} (A V Vinv : Mat R n) (eigs : Fin n → Cx R)
    (hA : A = matMul V (matMul (diagMat eigs) Vinv))
    (hVVinv : matMul V Vinv = idMat n)
    (hVinvV : matMul Vinv V = idMat n)
    {normV2 normVinv2 R2 : R}
    (hV2_nn : 0 ≤ normV2) (_hVinv2_nn : 0 ≤ normVinv2) (hR2_nn : 0 ≤ R2)
    (hV_op : ∀ x : Vec R n, vnormSq (matVec V x) ≤ normV2 * vnormSq x)
    (hVinv_op : ∀ x : Vec R n, vnormSq (matVec Vinv x) ≤ normVinv2 * vnormSq x)
    (c : Cx R) (heig : ∀ j : Fin n, normSq (eigs j + c) ≤ R2)
    (k : Nat) (u : Vec R n) :
    vnormSq (matVec (matPow (shiftMat A c) k) u) ≤
    (normV2 * normVinv2) * (rpow R2 k * vnormSq u) := by
  rw [matPow_shift_diag A V Vinv eigs hA hVVinv hVinvV c k u]
  have h1 := hV_op (fun j => Cx.pow (eigs j + c) k * matVec Vinv u j)
  have h2 : vnormSq (fun j => Cx.pow (eigs j + c) k * matVec Vinv u j) ≤
            rpow R2 k * vnormSq (matVec Vinv u) := by
    unfold vnormSq
    rw [← finSum_mul_left]
    apply finSum_le_finSum
    intro j
    rw [normSq_mul, normSq_pow]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (normSq_nonneg _) (heig j) k) (normSq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 hV2_nn
  have h4 := mul_le_mul_of_nonneg_left (hVinv_op u) (mul_nonneg _ _ hV2_nn (rpow_nonneg hR2_nn k))
  rw [mul_assoc normV2 (rpow R2 k) (vnormSq (matVec Vinv u))] at h4
  have hle := le_trans _ _ _ h1 (le_trans _ _ _ h3 h4)
  have hsw : normV2 * rpow R2 k * (normVinv2 * vnormSq u) =
             (normV2 * normVinv2) * (rpow R2 k * vnormSq u) := by ac_rfl
  rw [hsw] at hle
  exact hle

theorem power_iter_lower {n : Nat} (A V Vinv : Mat R n) (eigs : Fin n → Cx R)
    (hA : A = matMul V (matMul (diagMat eigs) Vinv))
    (hVVinv : matMul V Vinv = idMat n)
    (hVinvV : matMul Vinv V = idMat n)
    {normVinv2 : R}
    (hVinv_op : ∀ x : Vec R n, vnormSq (matVec Vinv x) ≤ normVinv2 * vnormSq x)
    (c : Cx R) (k : Nat) (u : Vec R n) (j : Fin n) :
    rpow (normSq (eigs j + c)) k * normSq (matVec Vinv u j) ≤
    normVinv2 * vnormSq (matVec (matPow (shiftMat A c) k) u) := by
  let y := matVec (matPow (shiftMat A c) k) u
  have hy_op := hVinv_op y
  have hy_diag : matVec Vinv y = fun i => Cx.pow (eigs i + c) k * matVec Vinv u i := by
    dsimp only [y]
    rw [matPow_shift_diag A V Vinv eigs hA hVVinv hVinvV c k u]
    rw [← matVec_matMul, hVinvV, matVec_id]
  have hsingle : normSq (matVec Vinv y j) ≤ vnormSq (matVec Vinv y) := by
    unfold vnormSq
    exact finSum_single_le (fun i => normSq_nonneg _) j
  rw [hy_diag] at hsingle hy_op
  have hcoord : normSq (Cx.pow (eigs j + c) k * matVec Vinv u j) =
                rpow (normSq (eigs j + c)) k * normSq (matVec Vinv u j) := by
    rw [normSq_mul, normSq_pow]
  rw [hcoord] at hsingle
  exact le_trans _ _ _ hsingle hy_op

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => change finSum m (fun _ => (0 : R)) + 0 = 0; rw [ih, add_zero]

theorem finSum_delta (n : Nat) (j : Fin n) (x : R) :
    finSum n (fun k => if k = j then x else 0) = x := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    change finSum m (fun i => if i.castSucc = j then x else 0) +
           (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j then x else 0) = x
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hlt | heq
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := by
        intro h; exact Nat.ne_of_gt hlt (congrArg Fin.val h)
      have hite : (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j then x else 0) = 0 := by
        split
        · contradiction
        · rfl
      rw [hite, add_zero]
      have hfun : (fun i : Fin m => if i.castSucc = j then x else 0) =
                  (fun i : Fin m => if i = ⟨j.val, hlt⟩ then x else 0) := by
        funext i
        split <;> split
        · rfl
        · next h1 h2 => exact False.elim (h2 (Fin.ext (congrArg (Fin.val (n := m + 1)) h1)))
        · next h1 h2 => exact False.elim (h1 (Fin.ext (congrArg (Fin.val (n := m)) h2)))
        · rfl
      rw [hfun]
      exact ih ⟨j.val, hlt⟩
    · have hj : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j := Fin.ext heq.symm
      have hite : (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j then x else 0) = x := by
        split
        · rfl
        · contradiction
      rw [hite]
      have hfun : (fun i : Fin m => if i.castSucc = j then x else 0) = (fun _ => 0) := by
        funext i
        have hne : i.castSucc ≠ j := by
          intro h; have hv : (i.castSucc : Fin (m + 1)).val = j.val := congrArg Fin.val h
          change i.val = j.val at hv
          rw [heq] at hv
          exact Nat.ne_of_lt i.isLt hv
        split
        · contradiction
        · rfl
      rw [hfun, finSum_zero, zero_add]

theorem row_norm_lower {n : Nat} (V Vinv : Mat R n)
    (hVinvV : matMul Vinv V = idMat n)
    {normV2 : R}
    (hV_op : ∀ x : Vec R n, vnormSq (matVec V x) ≤ normV2 * vnormSq x)
    (j : Fin n) :
    1 ≤ normV2 * finSum n (fun l => normSq (Vinv j l)) := by
  have hjj : matMul Vinv V j j = idMat n j j := by rw [hVinvV]
  unfold matMul idMat at hjj
  have hidjj : (if j = j then (1 : Cx R) else 0) = 1 := by
    split
    · rfl
    · contradiction
  rw [hidjj] at hjj
  have h1 : (1 : R) = normSq (1 : Cx R) := normSq_one.symm
  rw [← hjj] at h1
  have hcs := cFinSum_cauchy_schwarz n (fun l => Vinv j l) (fun l => V l j)
  let ej : Vec R n := fun l => if l = j then 1 else 0
  have hVej : matVec V ej = fun l => V l j := by
    funext l
    unfold matVec
    have hfun : (fun k : Fin n => V l k * ej k) = (fun k : Fin n => if k = j then V l j else 0) := by
      funext k
      dsimp only [ej]
      split
      · next h => rw [h, cx_mul_one]
      · rw [cx_mul_zero]
    rw [hfun, cFinSum_delta]
  have hVej_norm : vnormSq ej = 1 := by
    unfold vnormSq ej
    have hfun : (fun l : Fin n => normSq (if l = j then (1 : Cx R) else 0)) =
                (fun l : Fin n => if l = j then (1 : R) else 0) := by
      funext l
      split
      · exact normSq_one
      · exact normSq_zero
    rw [hfun]
    exact finSum_delta n j 1
  have hcol : finSum n (fun l => normSq (V l j)) ≤ normV2 := by
    have hop := hV_op ej
    rw [hVej, hVej_norm, mul_one] at hop
    exact hop
  have hmul : finSum n (fun l => normSq (Vinv j l)) * finSum n (fun l => normSq (V l j)) ≤
              normV2 * finSum n (fun l => normSq (Vinv j l)) := by
    have hm := mul_le_mul_of_nonneg_left hcol (finSum_nonneg (fun l => normSq_nonneg (Vinv j l)))
    rw [mul_comm (finSum n (fun l => normSq (Vinv j l))) normV2] at hm
    exact hm
  rw [← h1] at hcs
  exact le_trans _ _ _ hcs hmul

end Matrices

-- ============================================================
-- Part 4: Main Spectral-Separation Theorem (Problem 3.9)
-- ============================================================

section GapFreeTheorem
variable {R : Type} [OrderedField R]

open OrderedField Cx

theorem natCast_add (a b : Nat) : (natCast (a + b) : R) = natCast a + natCast b := by
  induction b with
  | zero => change natCast a = natCast a + 0; rw [add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    have hsucc : ∀ m : Nat, (natCast (m + 1) : R) = natCast m + 1 := by
      intro m; cases m with
      | zero => change (1 : R) = 0 + 1; rw [zero_add]
      | succ p => rfl
    rw [hsucc (a + k), ih, hsucc k, add_assoc]

theorem natCast_mul (a b : Nat) : (natCast (a * b) : R) = natCast a * natCast b := by
  induction b with
  | zero => change (0 : R) = natCast a * 0; rw [mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih]
    have hsucc : (natCast (k + 1) : R) = natCast k + 1 := by
      cases k with
      | zero => change (1 : R) = 0 + 1; rw [zero_add]
      | succ p => rfl
    rw [hsucc, left_distrib, mul_one]

theorem natCast_le {a b : Nat} (h : a ≤ b) : (natCast a : R) ≤ natCast b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [natCast_add]
  have h1 := add_le_add_left (0 : R) (natCast k) (natCast a) (natCast_nonneg k)
  rw [add_zero] at h1
  exact h1

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : R) < natCast n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k =>
    cases k with
    | zero => exact zero_lt_one
    | succ m =>
      have hsucc : (natCast (m + 2) : R) = natCast (m + 1) + 1 := rfl
      rw [hsucc]
      have hnn := natCast_nonneg (R := R) (m + 1)
      exact lt_of_lt_of_le zero_lt_one (by
        have h1 := add_le_add_right hnn 1
        rw [zero_add] at h1
        exact h1)

private theorem div_le_div_of_nonneg_right {a b c : R} (hc : 0 < c) (hab : a ≤ b) :
    a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hc))

private theorem div_mul_cancel_pos {a c : R} (hc : 0 < c) : (a / c) * c = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_comm (inv c) c, mul_inv_cancel c (ne_of_gt hc), mul_one]

private theorem mul_div_cancel_pos {a c : R} (hc : 0 < c) : (c * a) / c = a := by
  rw [div_eq_mul_inv, mul_comm c a, mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one]

private theorem div_nat_le_one {a b : Nat} (hb : 0 < b) (hab : a ≤ b) :
    (natCast a : R) / natCast b ≤ 1 := by
  have hbpos : (0 : R) < natCast b := natCast_pos hb
  have h := div_le_div_of_nonneg_right hbpos (natCast_le (R := R) hab)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_cancel (natCast b) (ne_of_gt hbpos)] at h
  rw [div_eq_mul_inv]
  exact h

private theorem nat_mul_eq (a b c : Nat) (h : a * b = c) :
    (natCast a : R) * natCast b = natCast c := by
  rw [← natCast_mul, h]

private theorem nat_add_eq (a b c : Nat) (h : a + b = c) :
    (natCast a : R) + natCast b = natCast c := by
  rw [← natCast_add, h]

private theorem inv_mul_inv {a b : R} (ha : 0 < a) (hb : 0 < b) :
    inv a * inv b = inv (a * b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hc : (inv a * inv b) * (a * b) = 1 := by
    have hsw : (inv a * inv b) * (a * b) = (a * inv a) * (b * inv b) := by ac_rfl
    rw [hsw, mul_inv_cancel a (ne_of_gt ha), mul_inv_cancel b (ne_of_gt hb), mul_one]
  have hd := congrArg (· * inv (a * b)) hc
  rw [mul_assoc, mul_inv_cancel (a * b) (ne_of_gt hab), mul_one, one_mul] at hd
  exact hd

private theorem cancel_common_factor {a b c : R} (hc : 0 < c) (hb : 0 < b) :
    (c * a) * inv (c * b) = a * inv b := by
  rw [← inv_mul_inv hc hb]
  have hsw : (c * a) * (inv c * inv b) = (c * inv c) * (a * inv b) := by ac_rfl
  rw [hsw, mul_inv_cancel c (ne_of_gt hc), one_mul]

theorem step1_radius_bounds {r_true r_hat η : R}
    (hr_true : 0 < r_true) (hη0 : 0 ≤ η) (hη5 : 5 * η ≤ 1)
    (hlo : (1 - η) * r_true ≤ r_hat)
    (hhi : r_hat ≤ r_true / (1 - η)) :
    let r := r_hat / (1 - η)
    r_true ≤ r ∧ r ≤ (1 + 3 * η) * r_true := by
  have h5pos : (0 : R) < 5 := natCast_pos (by decide)
  have hη1 : η ≤ 1 / 5 := by
    have h1 := div_le_div_of_nonneg_right h5pos hη5
    rw [mul_div_cancel_pos h5pos] at h1
    exact h1
  have h15 : (1 : R) / 5 < 1 := by
    have hlt : (1 : R) < 5 := by
      have h4pos : (0 : R) < natCast 4 := natCast_pos (by decide)
      have hsucc : (5 : R) = natCast 4 + 1 := rfl
      rw [hsucc]
      have hle : (1 : R) ≤ natCast 4 + 1 := by
        have h := add_le_add_right (le_of_lt h4pos) 1; rw [zero_add] at h; exact h
      rw [lt_iff_le_not_le]
      refine ⟨hle, ?_⟩
      intro hrev
      have h0' := add_le_add_right hrev (-1)
      rw [add_assoc, add_right_neg, add_zero] at h0'
      exact ((lt_iff_le_not_le _ _).mp h4pos).2 h0'
    have h2 : (1 : R) / 5 ≤ 1 := div_nat_le_one (by decide : 0 < 5) (by decide : 1 ≤ 5)
    rw [lt_iff_le_not_le]
    refine ⟨h2, ?_⟩
    intro hrev
    have h3 := mul_le_mul_of_nonneg_right hrev (le_of_lt h5pos)
    rw [div_mul_cancel_pos h5pos, one_mul] at h3
    exact ((lt_iff_le_not_le _ _).mp hlt).2 h3
  have hη_lt1 : η < 1 := lt_of_le_of_lt hη1 h15
  have h1mη_pos : 0 < 1 - η := by
    rw [lt_iff_le_not_le]
    refine ⟨sub_nonneg_of_le (le_of_lt hη_lt1), ?_⟩
    intro hrev
    have h2 := add_le_add_right hrev η
    rw [sub_add_cancel, zero_add] at h2
    exact ((lt_iff_le_not_le _ _).mp hη_lt1).2 h2
  dsimp only
  constructor
  · have h1 := div_le_div_of_nonneg_right h1mη_pos hlo
    rw [mul_div_cancel_pos h1mη_pos] at h1
    exact h1
  · have h1 := div_le_div_of_nonneg_right h1mη_pos hhi
    have hsq_eq : (r_true / (1 - η)) / (1 - η) = r_true * inv ((1 - η) * (1 - η)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, inv_mul_inv h1mη_pos h1mη_pos]
    have hpoly : 1 ≤ ((1 - η) * (1 - η)) * (1 + 3 * η) := by
      have hid : ((1 - η) * (1 - η)) * (1 + 3 * η) =
                 1 + (η * (1 - 5 * η) + 3 * (η * (η * η))) := by
        have h3 : (3 : R) = 1 + 1 + 1 := rfl
        have h5 : (5 : R) = 1 + 1 + 1 + 1 + 1 := rfl
        have h2 : (2 : R) = 1 + 1 := rfl
        have h3x : ∀ x : R, 3 * x = x + x + x := by
          intro x; rw [h3, right_distrib, right_distrib, one_mul]
        have h5x : ∀ x : R, 5 * x = x + x + x + x + x := by
          intro x; rw [h5, right_distrib, right_distrib, right_distrib, right_distrib, one_mul]
        have stepA : (1 - η) * (1 + 3 * η) = (1 + (η + η)) + (-(η * η) + -(η * η) + -(η * η)) := by
          rw [sub_eq_add_neg, right_distrib, one_mul, h3x η, left_distrib, mul_one]
          simp only [left_distrib, neg_mul]
          have hpair : (1 + (η + η + η)) + (-η + (-(η * η) + -(η * η) + -(η * η))) =
                       (1 + (η + η)) + (-(η * η) + -(η * η) + -(η * η)) + (η + -η) := by ac_rfl
          rw [hpair, add_right_neg, add_zero]
        have stepB : η * ((1 + (η + η)) + (-(η * η) + -(η * η) + -(η * η))) =
                     (η + (η * η + η * η)) + (-(η * (η * η)) + -(η * (η * η)) + -(η * (η * η))) := by
          simp only [left_distrib, mul_one, mul_neg]
        rw [mul_assoc, stepA, sub_eq_add_neg 1 η, right_distrib, one_mul, neg_mul, stepB]
        simp only [neg_add, neg_neg]
        rw [sub_eq_add_neg 1 (5 * η), h5x η, left_distrib, mul_one, mul_neg]
        simp only [left_distrib, neg_add]
        rw [h3x (η * (η * η))]
        have hpair2 :
            (1 + (η + η) + (-(η * η) + -(η * η) + -(η * η))) +
              (-η + (-(η * η) + -(η * η)) + (η * (η * η) + η * (η * η) + η * (η * η))) =
            1 + (η + (-(η * η) + -(η * η) + -(η * η) + -(η * η) + -(η * η)) +
                (η * (η * η) + η * (η * η) + η * (η * η))) + (η + -η) := by ac_rfl
        rw [hpair2, add_right_neg, add_zero]
      rw [hid]
      have hterm1 : 0 ≤ η * (1 - 5 * η) := mul_nonneg _ _ hη0 (sub_nonneg_of_le hη5)
      have hterm2 : 0 ≤ 3 * (η * (η * η)) :=
        mul_nonneg _ _ (natCast_nonneg 3) (mul_nonneg _ _ hη0 (mul_nonneg _ _ hη0 hη0))
      have hsum : 0 ≤ η * (1 - 5 * η) + 3 * (η * (η * η)) := by
        rw [← add_zero (0 : R)]; exact add_le_add hterm1 hterm2
      have hfin := add_le_add_left 0 _ 1 hsum
      rw [add_zero] at hfin
      exact hfin
    have hinv_le : inv ((1 - η) * (1 - η)) ≤ 1 + 3 * η := by
      have hpos2 : 0 < (1 - η) * (1 - η) := mul_pos h1mη_pos h1mη_pos
      have hm := mul_le_mul_of_nonneg_left hpoly (le_of_lt (inv_pos hpos2))
      rw [mul_one, ← mul_assoc, mul_comm (inv _) _, mul_inv_cancel _ (ne_of_gt hpos2), one_mul] at hm
      exact hm
    have hr_le := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hr_true)
    rw [← hsq_eq, mul_comm r_true (1 + 3 * η)] at hr_le
    exact le_trans _ _ _ h1 hr_le

/-- Core Spectral-Separation Theorem for Problem 3.9 (`problem:gapfreelambda`):
    Given diagonalizable eigenvalues `eigs` with largest modulus `r_true > 0`
    attained at `eigs j1 = smul r_true u1` (`normSq u1 = 1`),
    a normalized scale `r ∈ [r_true, (1 + 3*η)*r_true]` where `η = ε^2 / 64`,
    a unit-circle net point `c_star` within `ε/8` of `u1`,
    and a winning unit-circle shift `c_hat` whose shifted spectral radius estimator `rho_hat ≥ rho_star`
    satisfies:
      - `(1 - η')^2 * normSq (smul (inv r) (eigs j1) + c_star) ≤ rho_star^2`
      - `((1 - η') * rho_hat)^2 ≤ normSq (smul (inv r) (eigs j') + c_hat)`
    where `η' = ε^2 / 64`,
    the returned value `lam := smul r c_hat` and eigenvalue `lam' := eigs j'` satisfy:
      1. `((1 - ε) * r_true)^2 ≤ normSq lam'`   (i.e. `|λ'| ≥ (1 - ε)|λ_1|`)
      2. `normSq (lam - lam') ≤ (ε * r_true)^2` (i.e. `|λ - λ'| ≤ ε |λ_1|`). -/
theorem gapfree_largest_eigenvalue {n : Nat} (eigs : Fin n → Cx R)
    {ε r_true r : R}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hr_true : 0 < r_true)
    (hr_lo : r_true ≤ r)
    (hr_hi : r ≤ (1 + 3 * ((ε * ε) / 64)) * r_true)
    (heigs_bd : ∀ j : Fin n, normSq (eigs j) ≤ r_true * r_true)
    (j1 : Fin n) (u1 c_star c_hat : Cx R)
    (hu1_unit : normSq u1 = 1)
    (heig1 : eigs j1 = smul r_true u1)
    (hcstar_unit : normSq c_star = 1)
    (hchat_unit : normSq c_hat = 1)
    (hcstar_close : normSq (u1 - c_star) ≤ (ε / 8) * (ε / 8))
    {rho_star rho_hat : R}
    (hrho_nn : 0 ≤ rho_star) (hrho_max : rho_star ≤ rho_hat)
    (hrho_star_lo : (1 - (ε * ε) / 64) * (1 - (ε * ε) / 64) *
      normSq (smul (inv r) (eigs j1) + c_star) ≤ rho_star * rho_star)
    (j' : Fin n)
    (hrho_hat_hi : ((1 - (ε * ε) / 64) * rho_hat) * ((1 - (ε * ε) / 64) * rho_hat) ≤
      normSq (smul (inv r) (eigs j') + c_hat)) :
    ((1 - ε) * r_true) * ((1 - ε) * r_true) ≤ normSq (eigs j') ∧
    normSq (smul r c_hat - eigs j') ≤ (ε * r_true) * (ε * r_true) := by
  let η : R := (ε * ε) / 64
  have h64pos : (0 : R) < 64 := natCast_pos (by decide)
  have h8pos : (0 : R) < 8 := natCast_pos (by decide)
  have h32pos : (0 : R) < 32 := natCast_pos (by decide)
  have h16pos : (0 : R) < 16 := natCast_pos (by decide)
  have h10pos : (0 : R) < 10 := natCast_pos (by decide)
  have h100pos : (0 : R) < 100 := natCast_pos (by decide)
  have hr_pos : 0 < r := lt_of_lt_of_le hr_true hr_lo
  have hε_nn : 0 ≤ ε := le_of_lt hε_pos
  have hε2_nn : 0 ≤ ε * ε := mul_nonneg _ _ hε_nn hε_nn
  have hε2_le1 : ε * ε ≤ 1 := by
    have h := mul_le_mul hε_le hε_le hε_nn zero_le_one
    rw [mul_one] at h; exact h
  have hη_nn : 0 ≤ η := div_nonneg hε2_nn h64pos
  have hη_le : η ≤ 1 / 64 := div_le_div_of_nonneg_right h64pos hε2_le1
  have h1mη_nn : 0 ≤ 1 - η :=
    sub_nonneg_of_le (le_trans _ _ _ hη_le (div_nat_le_one (by decide : 0 < 64) (by decide : 1 ≤ 64)))
  let μ : Fin n → Cx R := fun j => smul (inv r) (eigs j)
  have hμ_bd : ∀ j : Fin n, normSq (μ j) ≤ 1 := by
    intro j
    dsimp only [μ]
    rw [normSq_smul]
    have hinv_nn : 0 ≤ inv r := le_of_lt (inv_pos hr_pos)
    have h1 := mul_le_mul_of_nonneg_left (le_trans _ _ _ (heigs_bd j) (sq_le_sq_of_nonneg (le_of_lt hr_true) hr_lo)) (mul_nonneg _ _ hinv_nn hinv_nn)
    have h2 : (inv r * inv r) * (r * r) = 1 := by
      have hsw : (inv r * inv r) * (r * r) = (r * inv r) * (r * inv r) := by ac_rfl
      rw [hsw, mul_inv_cancel r (ne_of_gt hr_pos), mul_one]
    rw [h2] at h1
    exact h1
  let s1 : R := inv r * r_true
  have hs1_nn : 0 ≤ s1 := mul_nonneg _ _ (le_of_lt (inv_pos hr_pos)) (le_of_lt hr_true)
  have hs1_le1 : s1 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hr_lo (le_of_lt (inv_pos hr_pos))
    rw [mul_comm (inv r) r, mul_inv_cancel r (ne_of_gt hr_pos)] at h
    exact h
  have hs1_lo : 1 - 3 * η ≤ s1 := by
    have h3η_le1 : 3 * η ≤ 1 := by
      have h1 : 3 * η ≤ 3 * (1 / 64) := mul_le_mul_of_nonneg_left hη_le (natCast_nonneg 3)
      have h2 : (3 : R) * (1 / 64) ≤ 1 := by
        rw [div_eq_mul_inv, ← mul_assoc, mul_one, ← div_eq_mul_inv]
        exact div_nat_le_one (by decide : 0 < 64) (by decide : 3 ≤ 64)
      exact le_trans _ _ _ h1 h2
    have h1m3_nn : 0 ≤ 1 - 3 * η := sub_nonneg_of_le h3η_le1
    have hmul := mul_le_mul_of_nonneg_left hr_hi h1m3_nn
    have hid : (1 - 3 * η) * (1 + 3 * η) = 1 - (3 * η) * (3 * η) := by
      rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib,
          one_mul, one_mul, mul_one, neg_mul]
      have hsw : 1 + 3 * η + (-(3 * η) + -((3 * η) * (3 * η))) =
                 1 + (3 * η + -(3 * η)) + -((3 * η) * (3 * η)) := by ac_rfl
      rw [hsw, add_right_neg, add_zero, sub_eq_add_neg]
    rw [← mul_assoc, hid] at hmul
    have hle1 : 1 - (3 * η) * (3 * η) ≤ 1 := by
      have h2 := sub_le_sub_left (sq_nonneg (3 * η)) 1
      rw [sub_eq_add_neg 1 0, neg_zero, add_zero] at h2
      exact h2
    have hmul2 := mul_le_mul_of_nonneg_right hle1 (le_of_lt hr_true)
    rw [one_mul] at hmul2
    have hfin := mul_le_mul_of_nonneg_left (le_trans _ _ _ hmul hmul2) (le_of_lt (inv_pos hr_pos))
    rw [← mul_assoc, mul_comm (inv r) (1 - 3 * η), mul_assoc (1 - 3 * η) (inv r) r,
        mul_comm (inv r) r, mul_inv_cancel r (ne_of_gt hr_pos), mul_one] at hfin
    exact hfin
  have hμ1_eq : μ j1 = smul s1 u1 := by
    change smul (inv r) (eigs j1) = smul (inv r * r_true) u1
    rw [heig1]
    unfold smul
    dsimp only
    rw [mul_assoc, mul_assoc]
  have hμ1_diff : normSq (μ j1 - u1) ≤ (3 * η) * (3 * η) := by
    have hsub : μ j1 - u1 = smul (s1 - 1) u1 := by
      rw [hμ1_eq]
      change (⟨s1 * u1.re - u1.re, s1 * u1.im - u1.im⟩ : Cx R) = ⟨(s1 - 1) * u1.re, (s1 - 1) * u1.im⟩
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, right_distrib, right_distrib,
          neg_mul, one_mul, neg_mul, one_mul]
    rw [hsub, normSq_smul, hu1_unit, mul_one]
    have hle : (s1 - 1) * (s1 - 1) = (1 - s1) * (1 - s1) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      have hneg : s1 + -1 = -(1 + -s1) := by rw [neg_add, neg_neg, add_comm]
      rw [hneg, neg_mul_neg]
    rw [hle]
    have h1ms : 1 - s1 ≤ 3 * η := by
      have h := sub_le_sub_left hs1_lo 1
      rw [sub_eq_add_neg 1 (1 - 3 * η), sub_eq_add_neg 1 (3 * η), neg_add, neg_neg,
          ← add_assoc, add_right_neg, zero_add] at h
      exact h
    exact sq_le_sq_of_nonneg (sub_nonneg_of_le hs1_le1) h1ms
  have hμ1_cstar : normSq (μ j1 - c_star) ≤ (ε * ε) / 32 := by
    have hsum : μ j1 - c_star = (μ j1 - u1) + (u1 - c_star) := by
      change (⟨(μ j1).re - c_star.re, (μ j1).im - c_star.im⟩ : Cx R) =
             ⟨((μ j1).re - u1.re) + (u1.re - c_star.re),
              ((μ j1).im - u1.im) + (u1.im - c_star.im)⟩
      have hid1 : ∀ x y z : R, x - z = (x - y) + (y - z) := by
        intro x y z
        simp only [sub_eq_add_neg]
        rw [add_assoc x (-y) (y + -z), ← add_assoc (-y) y (-z), add_left_neg, zero_add]
      rw [hid1 (μ j1).re u1.re c_star.re, hid1 (μ j1).im u1.im c_star.im]
    rw [hsum]
    have htri := triangle_sq (μ j1 - u1) (u1 - c_star)
      (mul_nonneg _ _ (natCast_nonneg 3) hη_nn) (div_nonneg hε_nn h8pos) hμ1_diff hcstar_close
    -- Bound 3*η + ε/8 ≤ (11*ε)/64
    have hε2_le_ε : ε * ε ≤ ε := by
      have h := mul_le_mul_of_nonneg_left hε_le hε_nn
      rw [mul_one] at h; exact h
    have hη_le_ε : η ≤ ε / 64 := div_le_div_of_nonneg_right h64pos hε2_le_ε
    have h3η_le : 3 * η ≤ (3 * ε) / 64 := by
      have h := mul_le_mul_of_nonneg_left hη_le_ε (natCast_nonneg 3)
      simp only [div_eq_mul_inv] at h ⊢
      rw [← mul_assoc] at h
      exact h
    have hε8_eq : ε / 8 = (8 * ε) / 64 := by
      have h64_eq : (64 : R) = 8 * 8 := (nat_mul_eq 8 8 64 (by decide)).symm
      simp only [div_eq_mul_inv]
      rw [h64_eq]
      have hinv64 : (8 : R) * inv (8 * 8) = inv 8 := by
        have hc := cancel_common_factor (R := R) (a := (1 : R)) h8pos h8pos
        rw [mul_one, one_mul] at hc
        exact hc
      have hsw : 8 * ε * inv (8 * 8) = ε * (8 * inv (8 * 8)) := by ac_rfl
      rw [hsw, hinv64]
    have hsum_le : 3 * η + ε / 8 ≤ (11 * ε) / 64 := by
      have hε8_le : ε / 8 ≤ (8 * ε) / 64 := by rw [hε8_eq]; exact le_refl _
      have h := add_le_add h3η_le hε8_le
      have hadd_div : (3 * ε) / 64 + (8 * ε) / 64 = (11 * ε) / 64 := by
        simp only [div_eq_mul_inv]
        rw [← right_distrib, ← right_distrib]
        have h38 : (3 : R) + 8 = 11 := nat_add_eq 3 8 11 (by decide)
        rw [h38]
      rw [hadd_div] at h
      exact h
    have hsum_nn : 0 ≤ 3 * η + ε / 8 := by
      rw [← add_zero (0 : R)]
      exact add_le_add (mul_nonneg _ _ (natCast_nonneg 3) hη_nn) (div_nonneg hε_nn h8pos)
    have hsq1 := le_trans _ _ _ htri (sq_le_sq_of_nonneg hsum_nn hsum_le)
    have hsq2 : ((11 * ε) / 64) * ((11 * ε) / 64) ≤ (ε * ε) / 32 := by
      have h4096pos : (0 : R) < 4096 := natCast_pos (by decide)
      have h121 : (121 : R) ≤ 128 := natCast_le (by decide)
      have hm := div_le_div_of_nonneg_right h4096pos (mul_le_mul_of_nonneg_right h121 hε2_nn)
      have hL_eq : ((11 * ε) / 64) * ((11 * ε) / 64) = (121 * (ε * ε)) / 4096 := by
        simp only [div_eq_mul_inv]
        have h11 : (11 : R) * 11 = 121 := nat_mul_eq 11 11 121 (by decide)
        have h64sq : (64 : R) * 64 = 4096 := nat_mul_eq 64 64 4096 (by decide)
        have hinv4096 : inv (64 : R) * inv 64 = inv 4096 := by
          rw [inv_mul_inv h64pos h64pos, h64sq]
        have hsw : (11 * ε * inv 64) * (11 * ε * inv 64) = (11 * 11) * (ε * ε) * (inv 64 * inv 64) := by ac_rfl
        rw [hsw, h11, hinv4096]
      have hR_eq : (128 * (ε * ε)) / 4096 = (ε * ε) / 32 := by
        have h128 : (4096 : R) = 128 * 32 := (nat_mul_eq 128 32 4096 (by decide)).symm
        have h128pos : (0 : R) < 128 := natCast_pos (by decide)
        simp only [div_eq_mul_inv]
        rw [h128]
        have hinv : (128 : R) * inv (128 * 32) = inv 32 := by
          have hc := cancel_common_factor (R := R) (a := (1 : R)) h128pos h32pos
          rw [mul_one, one_mul] at hc
          exact hc
        have hsw : 128 * (ε * ε) * inv (128 * 32) = (ε * ε) * (128 * inv (128 * 32)) := by ac_rfl
        rw [hsw, hinv]
      rw [← hL_eq, hR_eq] at hm
      exact hm
    exact le_trans _ _ _ hsq1 hsq2
  -- Lower bound on normSq (μ j1 + c_star) via parallelogram law
  have hμ1_norm_lo : 1 - 6 * η ≤ normSq (μ j1) := by
    have h1m3_nn : 0 ≤ 1 - 3 * η := by
      have h3η_le1 : 3 * η ≤ 1 := by
        have h1 : 3 * η ≤ 3 * (1 / 64) := mul_le_mul_of_nonneg_left hη_le (natCast_nonneg 3)
        have h2 : (3 : R) * (1 / 64) ≤ 1 := by
          have h := div_nat_le_one (R := R) (a := 3) (b := 64) (by decide) (by decide)
          simp only [div_eq_mul_inv] at h ⊢
          rw [one_mul]
          exact h
        exact le_trans _ _ _ h1 h2
      exact sub_nonneg_of_le h3η_le1
    have hs1sq := sq_le_sq_of_nonneg h1m3_nn hs1_lo
    rw [hμ1_eq, normSq_smul, hu1_unit, mul_one]
    have hid : 1 - 6 * η ≤ (1 - 3 * η) * (1 - 3 * η) := by
      have h6 : (6 : R) = 3 + 3 := (nat_add_eq 3 3 6 (by decide)).symm
      simp only [sub_eq_add_neg, right_distrib, left_distrib, one_mul, mul_one,
          neg_mul, mul_neg, neg_add, neg_neg]
      rw [h6, right_distrib, neg_add]
      have hsw : 1 + -(3 * η) + (-(3 * η) + (3 * η) * (3 * η)) =
                 (1 + (-(3 * η) + -(3 * η))) + (3 * η) * (3 * η) := by ac_rfl
      rw [hsw]
      have hle := add_le_add_left 0 ((3 * η) * (3 * η)) (1 + (-(3 * η) + -(3 * η))) (sq_nonneg _)
      rw [add_zero] at hle
      exact hle
    exact le_trans _ _ _ hid hs1sq
  have hplus_star : 4 - (7 * (ε * ε)) / 32 ≤ normSq (μ j1 + c_star) := by
    have hpar := parallelogram (μ j1) c_star
    have hsum_lo : 4 - (3 * (ε * ε)) / 16 ≤ 2 * normSq (μ j1) + 2 * normSq c_star := by
      rw [hcstar_unit, mul_one]
      have hm : 2 * (1 - 6 * η) ≤ 2 * normSq (μ j1) :=
        mul_le_mul_of_nonneg_left hμ1_norm_lo (natCast_nonneg 2)
      have ha := add_le_add_right hm 2
      have h2_1 : (2 : R) * (1 - 6 * η) + 2 = 4 - (3 * (ε * ε)) / 16 := by
        have h24 : (2 : R) + 2 = 4 := nat_add_eq 2 2 4 (by decide)
        have h12 : (2 : R) * 6 = 12 := nat_mul_eq 2 6 12 (by decide)
        have h12_64 : 12 * ((ε * ε) / 64) = (3 * (ε * ε)) / 16 := by
          have h64_eq : (64 : R) = 4 * 16 := (nat_mul_eq 4 16 64 (by decide)).symm
          have h12_eq : (12 : R) = 4 * 3 := (nat_mul_eq 4 3 12 (by decide)).symm
          simp only [div_eq_mul_inv]
          rw [h64_eq, h12_eq]
          have h4pos : (0 : R) < 4 := natCast_pos (by decide)
          have h4inv : (4 : R) * inv (4 * 16) = inv 16 := by
            have hc := cancel_common_factor (R := R) (a := (1 : R)) h4pos h16pos
            rw [mul_one, one_mul] at hc
            exact hc
          have hsw1 : 4 * 3 * ((ε * ε) * inv (4 * 16)) = 3 * (ε * ε) * (4 * inv (4 * 16)) := by ac_rfl
          rw [hsw1, h4inv]
        rw [sub_eq_add_neg, left_distrib, mul_one, mul_neg, ← mul_assoc, h12, h12_64]
        have hsw2 : 2 + -((3 * (ε * ε)) / 16) + 2 = (2 + 2) + -((3 * (ε * ε)) / 16) := by ac_rfl
        rw [hsw2, h24, sub_eq_add_neg]
      rw [h2_1] at ha
      exact ha
    have hsub := sub_le_sub hsum_lo hμ1_cstar
    have hpar_eq : normSq (μ j1 + c_star) =
        2 * normSq (μ j1) + 2 * normSq c_star - normSq (μ j1 - c_star) := by
      have hh := congrArg (· - normSq (μ j1 - c_star)) hpar
      rw [add_sub_cancel] at hh
      exact hh
    rw [← hpar_eq] at hsub
    have hrhs : 4 - (3 * (ε * ε)) / 16 - (ε * ε) / 32 = 4 - (7 * (ε * ε)) / 32 := by
      have h316 : (3 * (ε * ε)) / 16 = (6 * (ε * ε)) / 32 := by
        have h32_eq : (32 : R) = 2 * 16 := (nat_mul_eq 2 16 32 (by decide)).symm
        have h6_eq : (6 : R) = 2 * 3 := (nat_mul_eq 2 3 6 (by decide)).symm
        simp only [div_eq_mul_inv]
        rw [h32_eq, h6_eq]
        have h2pos : (0 : R) < 2 := natCast_pos (by decide)
        have h2inv : (2 : R) * inv (2 * 16) = inv 16 := by
          have hc := cancel_common_factor (R := R) (a := (1 : R)) h2pos h16pos
          rw [mul_one, one_mul] at hc
          exact hc
        have hsw : 2 * 3 * (ε * ε) * inv (2 * 16) = 3 * (ε * ε) * (2 * inv (2 * 16)) := by ac_rfl
        rw [hsw, h2inv]
      rw [h316, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← neg_add, sub_eq_add_neg]
      congr 1; congr 1
      simp only [div_eq_mul_inv]
      have h1e : (ε * ε) * inv 32 = (1 * (ε * ε)) * inv 32 := by rw [one_mul]
      rw [h1e, ← right_distrib, ← right_distrib]
      have h61 : (6 : R) + 1 = 7 := nat_add_eq 6 1 7 (by decide)
      rw [h61]
    rw [hrhs] at hsub
    exact hsub
  -- Combine estimator inequalities via (1 - η)^4 ≥ 1 - 4*η
  have hchain : ((1 - η) * (1 - η)) * ((1 - η) * (1 - η)) * normSq (μ j1 + c_star) ≤
                normSq (μ j' + c_hat) := by
    have h1 := mul_le_mul_of_nonneg_left hrho_star_lo (mul_nonneg _ _ h1mη_nn h1mη_nn)
    have hrho_sq : rho_star * rho_star ≤ rho_hat * rho_hat := sq_le_sq_of_nonneg hrho_nn hrho_max
    have h2 := mul_le_mul_of_nonneg_left hrho_sq (mul_nonneg _ _ h1mη_nn h1mη_nn)
    have hsw1 : ((1 - η) * (1 - η)) * (rho_hat * rho_hat) =
                ((1 - η) * rho_hat) * ((1 - η) * rho_hat) := by ac_rfl
    rw [hsw1] at h2
    have hsw2 : ((1 - η) * (1 - η)) * (((1 - η) * (1 - η)) * normSq (μ j1 + c_star)) =
                ((1 - η) * (1 - η)) * ((1 - η) * (1 - η)) * normSq (μ j1 + c_star) := by ac_rfl
    rw [hsw2] at h1
    exact le_trans _ _ _ h1 (le_trans _ _ _ h2 hrho_hat_hi)
  have hpow4 : 1 - (ε * ε) / 16 ≤ ((1 - η) * (1 - η)) * ((1 - η) * (1 - η)) := by
    have h1m2 : 1 - 2 * η ≤ (1 - η) * (1 - η) := by
      simp only [sub_eq_add_neg, right_distrib, left_distrib, one_mul, mul_one,
          neg_mul, mul_neg, neg_add, neg_neg]
      have h2η : (2 : R) * η = η + η := by
        have h2 : (2 : R) = 1 + 1 := rfl; rw [h2, right_distrib, one_mul]
      rw [h2η, neg_add]
      have hsw : 1 + -η + (-η + η * η) = (1 + (-η + -η)) + η * η := by ac_rfl
      rw [hsw]
      have hle := add_le_add_left 0 (η * η) (1 + (-η + -η)) (sq_nonneg _)
      rw [add_zero] at hle
      exact hle
    have h1m2_nn : 0 ≤ 1 - 2 * η := by
      have h2_64 : 2 * η ≤ 2 * (1 / 64) := mul_le_mul_of_nonneg_left hη_le (natCast_nonneg 2)
      have h2le : (2 : R) * (1 / 64) ≤ 1 := by
        have h := div_nat_le_one (R := R) (a := 2) (b := 64) (by decide) (by decide)
        simp only [div_eq_mul_inv] at h ⊢
        rw [one_mul]
        exact h
      exact sub_nonneg_of_le (le_trans _ _ _ h2_64 h2le)
    have hsq := sq_le_sq_of_nonneg h1m2_nn h1m2
    have h1m4 : 1 - 4 * η ≤ (1 - 2 * η) * (1 - 2 * η) := by
      simp only [sub_eq_add_neg, right_distrib, left_distrib, one_mul, mul_one,
          neg_mul, mul_neg, neg_add, neg_neg]
      have h4η : (4 : R) * η = 2 * η + 2 * η := by
        have h4 : (4 : R) = 2 + 2 := (nat_add_eq 2 2 4 (by decide)).symm
        rw [h4, right_distrib]
      rw [h4η, neg_add]
      have hsw : 1 + -(2 * η) + (-(2 * η) + (2 * η) * (2 * η)) =
                 (1 + (-(2 * η) + -(2 * η))) + (2 * η) * (2 * η) := by ac_rfl
      rw [hsw]
      have hle := add_le_add_left 0 ((2 * η) * (2 * η)) (1 + (-(2 * η) + -(2 * η))) (sq_nonneg _)
      rw [add_zero] at hle
      exact hle
    have h4η_eq : 4 * η = (ε * ε) / 16 := by
      have h64_eq : (64 : R) = 4 * 16 := (nat_mul_eq 4 16 64 (by decide)).symm
      dsimp only [η]
      simp only [div_eq_mul_inv]
      rw [h64_eq]
      have h4pos : (0 : R) < 4 := natCast_pos (by decide)
      have h4inv : (4 : R) * inv (4 * 16) = inv 16 := by
        have hc := cancel_common_factor (R := R) (a := (1 : R)) h4pos h16pos
        rw [mul_one, one_mul] at hc
        exact hc
      rw [mul_comm (ε * ε) (inv (4 * 16)), ← mul_assoc, h4inv, mul_comm]
    rw [h4η_eq] at h1m4
    exact le_trans _ _ _ h1m4 hsq
  have h1m16_nn : 0 ≤ 1 - (ε * ε) / 16 := by
    have hle1 : (ε * ε) / 16 ≤ 1 := by
      have h1_16 := div_le_div_of_nonneg_right h16pos hε2_le1
      have h16_1 := div_nat_le_one (R := R) (a := 1) (b := 16) (by decide) (by decide)
      exact le_trans _ _ _ h1_16 h16_1
    exact sub_nonneg_of_le hle1
  have h4m7_nn : 0 ≤ 4 - (7 * (ε * ε)) / 32 := by
    have hle4 : (7 * (ε * ε)) / 32 ≤ 4 := by
      have h1 : 7 * (ε * ε) ≤ 7 * 1 := mul_le_mul_of_nonneg_left hε2_le1 (natCast_nonneg 7)
      rw [mul_one] at h1
      have h2 : (7 : R) ≤ 128 := natCast_le (by decide)
      have h3 := div_le_div_of_nonneg_right h32pos (le_trans _ _ _ h1 h2)
      have h128 : (128 : R) / 32 = 4 := by
        have hm : (32 : R) * 4 = 128 := nat_mul_eq 32 4 128 (by decide)
        rw [← hm, mul_div_cancel_pos h32pos]
      rw [h128] at h3
      exact h3
    exact sub_nonneg_of_le hle4
  have hplus_hat_lo : 4 - (15 * (ε * ε)) / 32 ≤ normSq (μ j' + c_hat) := by
    have hm := mul_le_mul hpow4 hplus_star h4m7_nn (mul_nonneg _ _ (mul_nonneg _ _ h1mη_nn h1mη_nn) (mul_nonneg _ _ h1mη_nn h1mη_nn))
    have hprod_lo : 4 - (15 * (ε * ε)) / 32 ≤ (1 - (ε * ε) / 16) * (4 - (7 * (ε * ε)) / 32) := by
      simp only [sub_eq_add_neg, right_distrib, left_distrib, one_mul,
          neg_mul, mul_neg, neg_add, neg_neg]
      have h16_4 : -((ε * ε) / 16 * 4) = -((8 * (ε * ε)) / 32) := by
        congr 1
        have h32_eq : (32 : R) = 2 * 16 := (nat_mul_eq 2 16 32 (by decide)).symm
        have h8_eq : (8 : R) = 2 * 4 := (nat_mul_eq 2 4 8 (by decide)).symm
        simp only [div_eq_mul_inv]
        rw [h32_eq, h8_eq]
        have h2pos : (0 : R) < 2 := natCast_pos (by decide)
        have h2inv : (2 : R) * inv (2 * 16) = inv 16 := by
          have hc := cancel_common_factor (R := R) (a := (1 : R)) h2pos h16pos
          rw [mul_one, one_mul] at hc
          exact hc
        have hsw : 2 * 4 * (ε * ε) * inv (2 * 16) = (ε * ε) * (2 * inv (2 * 16)) * 4 := by ac_rfl
        rw [hsw, h2inv]
      have h15_eq : -((15 * (ε * ε)) / 32) = -((7 * (ε * ε)) / 32) + -((8 * (ε * ε)) / 32) := by
        rw [← neg_add]; congr 1
        simp only [div_eq_mul_inv]
        rw [← right_distrib, ← right_distrib]
        have h78 : (7 : R) + 8 = 15 := nat_add_eq 7 8 15 (by decide)
        rw [h78]
      have hterm_nn : 0 ≤ ((ε * ε) / 16) * ((7 * (ε * ε)) / 32) :=
        mul_nonneg _ _ (div_nonneg hε2_nn h16pos) (div_nonneg (mul_nonneg _ _ (natCast_nonneg 7) hε2_nn) h32pos)
      rw [h16_4]
      have hsw : 4 + -((8 * (ε * ε)) / 32) + (-((7 * (ε * ε)) / 32) + (ε * ε) / 16 * ((7 * (ε * ε)) / 32)) =
                 (4 + (-((7 * (ε * ε)) / 32) + -((8 * (ε * ε)) / 32))) + ((ε * ε) / 16 * ((7 * (ε * ε)) / 32)) := by ac_rfl
      rw [hsw, ← h15_eq, ← sub_eq_add_neg]
      have hle := add_le_add_left 0 _ (4 - (15 * (ε * ε)) / 32) hterm_nn
      rw [add_zero] at hle
      exact hle
    exact le_trans _ _ _ hprod_lo (le_trans _ _ _ hm hchain)
  -- Parallelogram law on (μ j') and c_hat gives normSq (μ j' - c_hat) ≤ 15/32 * ε^2
  have hdiff_hat : normSq (μ j' - c_hat) ≤ (15 * (ε * ε)) / 32 := by
    have hpar := parallelogram (μ j') c_hat
    have hsum_hi : 2 * normSq (μ j') + 2 * normSq c_hat ≤ 4 := by
      rw [hchat_unit, mul_one]
      have hm : 2 * normSq (μ j') ≤ 2 := by
        have h := mul_le_mul_of_nonneg_left (hμ_bd j') (natCast_nonneg 2)
        rw [mul_one] at h
        exact h
      have ha := add_le_add_right hm 2
      have h22 : (2 : R) + 2 = 4 := nat_add_eq 2 2 4 (by decide)
      rw [h22] at ha
      exact ha
    have hpar_eq : normSq (μ j' - c_hat) =
        2 * normSq (μ j') + 2 * normSq c_hat - normSq (μ j' + c_hat) := by
      have hh := congrArg (· - normSq (μ j' + c_hat)) hpar
      rw [add_comm (normSq (μ j' + c_hat)) (normSq (μ j' - c_hat)), add_sub_cancel] at hh
      exact hh
    rw [hpar_eq]
    have hsub := sub_le_sub hsum_hi hplus_hat_lo
    have hrhs : 4 - (4 - (15 * (ε * ε)) / 32) = (15 * (ε * ε)) / 32 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_right_neg, zero_add]
    rw [hrhs] at hsub
    exact hsub
  -- Check (15 * ε^2) / 32 ≤ (7 * ε / 10)^2
  have hdiff_710 : normSq (c_hat - μ j') ≤ ((7 * ε) / 10) * ((7 * ε) / 10) := by
    have hsym : normSq (c_hat - μ j') = normSq (μ j' - c_hat) := by
      have hneg : c_hat - μ j' = -(μ j' - c_hat) := by
        change (⟨c_hat.re - (μ j').re, c_hat.im - (μ j').im⟩ : Cx R) =
               ⟨-((μ j').re - c_hat.re), -((μ j').im - c_hat.im)⟩
        have h1 : ∀ a b : R, a - b = -(b - a) := by
          intro a b; rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        rw [h1 c_hat.re _, h1 c_hat.im _]
      rw [hneg, normSq_neg]
    rw [hsym]
    have h15_49 : (15 * (ε * ε)) / 32 ≤ ((7 * ε) / 10) * ((7 * ε) / 10) := by
      have h3200pos : (0 : R) < 3200 := natCast_pos (by decide)
      have h1500 : (1500 : R) ≤ 1568 := natCast_le (by decide)
      have hm := div_le_div_of_nonneg_right h3200pos (mul_le_mul_of_nonneg_right h1500 hε2_nn)
      have hL : (1500 * (ε * ε)) / 3200 = (15 * (ε * ε)) / 32 := by
        have h15_eq : (1500 : R) = 100 * 15 := (nat_mul_eq 100 15 1500 (by decide)).symm
        have h32_eq : (3200 : R) = 100 * 32 := (nat_mul_eq 100 32 3200 (by decide)).symm
        simp only [div_eq_mul_inv]
        rw [h15_eq, h32_eq]
        have hinv : (100 : R) * inv (100 * 32) = inv 32 := by
          have hc := cancel_common_factor (R := R) (a := (1 : R)) h100pos h32pos
          rw [mul_one, one_mul] at hc
          exact hc
        have hsw : 100 * 15 * (ε * ε) * inv (100 * 32) = 15 * (ε * ε) * (100 * inv (100 * 32)) := by ac_rfl
        rw [hsw, hinv]
      have hR : (1568 * (ε * ε)) / 3200 = ((7 * ε) / 10) * ((7 * ε) / 10) := by
        have h1568_eq : (1568 : R) = 32 * 49 := (nat_mul_eq 32 49 1568 (by decide)).symm
        have h3200_eq : (3200 : R) = 32 * 100 := (nat_mul_eq 32 100 3200 (by decide)).symm
        have h49_eq : (7 : R) * 7 = 49 := nat_mul_eq 7 7 49 (by decide)
        have h100_eq : (10 : R) * 10 = 100 := nat_mul_eq 10 10 100 (by decide)
        simp only [div_eq_mul_inv]
        rw [h1568_eq, h3200_eq]
        have hinv : (32 : R) * inv (32 * 100) = inv 100 := by
          have hc := cancel_common_factor (R := R) (a := (1 : R)) h32pos h100pos
          rw [mul_one, one_mul] at hc
          exact hc
        have hinv100 : inv (10 : R) * inv 10 = inv 100 := by
          rw [inv_mul_inv h10pos h10pos, h100_eq]
        have hswL : (32 * 49) * (ε * ε) * inv (32 * 100) = 49 * (ε * ε) * (32 * inv (32 * 100)) := by ac_rfl
        have hswR : (7 * ε * inv 10) * (7 * ε * inv 10) = (7 * 7) * (ε * ε) * (inv 10 * inv 10) := by ac_rfl
        rw [hswL, hinv, hswR, h49_eq, hinv100]
      rw [hL, hR] at hm
      exact hm
    exact le_trans _ _ _ hdiff_hat h15_49
  constructor
  · have h710_le : (7 * ε) / 10 ≤ ε := by
      have h1 : 7 * ε ≤ 10 * ε := mul_le_mul_of_nonneg_right (natCast_le (by decide : 7 ≤ 10)) hε_nn
      have h2 := div_le_div_of_nonneg_right h10pos h1
      rw [mul_div_cancel_pos h10pos] at h2
      exact h2
    have h710_le1 : (7 * ε) / 10 ≤ 1 := le_trans _ _ _ h710_le hε_le
    have h710_nn : 0 ≤ (7 * ε) / 10 := div_nonneg (mul_nonneg _ _ (natCast_nonneg 7) hε_nn) h10pos
    have hrev := rev_triangle_sq c_hat (μ j') zero_le_one h710_nn h710_le1
      (by rw [mul_one, hchat_unit]; exact le_refl 1) hdiff_710
    have h1mε_nn : 0 ≤ 1 - ε := sub_nonneg_of_le hε_le
    have h1mε_le : 1 - ε ≤ 1 - (7 * ε) / 10 := sub_le_sub_left h710_le 1
    have hμ'_lo : (1 - ε) * (1 - ε) ≤ normSq (μ j') :=
      le_trans _ _ _ (sq_le_sq_of_nonneg h1mε_nn h1mε_le) hrev
    have hr2_le : r_true * r_true ≤ r * r := sq_le_sq_of_nonneg (le_of_lt hr_true) hr_lo
    have heig_eq : normSq (eigs j') = (r * r) * normSq (μ j') := by
      dsimp only [μ]
      rw [normSq_smul]
      have hsw : (r * r) * ((inv r * inv r) * normSq (eigs j')) =
                 (r * inv r) * (r * inv r) * normSq (eigs j') := by ac_rfl
      rw [hsw, mul_inv_cancel r (ne_of_gt hr_pos), one_mul, one_mul]
    rw [heig_eq]
    have hprod := mul_le_mul hr2_le hμ'_lo (sq_nonneg (1 - ε)) (mul_nonneg _ _ (le_of_lt hr_pos) (le_of_lt hr_pos))
    have hsw : r_true * r_true * ((1 - ε) * (1 - ε)) = ((1 - ε) * r_true) * ((1 - ε) * r_true) := by ac_rfl
    rw [hsw] at hprod
    exact hprod
  · have hsub_eq : smul r c_hat - eigs j' = smul r (c_hat - μ j') := by
      have he : eigs j' = smul r (μ j') := by
        dsimp only [μ]
        change eigs j' = ⟨r * (inv r * (eigs j').re), r * (inv r * (eigs j').im)⟩
        rw [← mul_assoc, mul_inv_cancel r (ne_of_gt hr_pos), one_mul,
            ← mul_assoc, mul_inv_cancel r (ne_of_gt hr_pos), one_mul]
      rw [he]
      change (⟨r * c_hat.re - r * (μ j').re, r * c_hat.im - r * (μ j').im⟩ : Cx R) =
             ⟨r * (c_hat.re - (μ j').re), r * (c_hat.im - (μ j').im)⟩
      simp only [sub_eq_add_neg, left_distrib, mul_neg]
    rw [hsub_eq, normSq_smul]
    have h67_bound : r ≤ (67 * r_true) / 64 := by
      have h1 : 1 + 3 * η ≤ (67 : R) / 64 := by
        have h3η : 3 * η ≤ 3 / 64 := by
          have hm := mul_le_mul_of_nonneg_left hη_le (natCast_nonneg 3)
          simp only [div_eq_mul_inv] at hm ⊢
          rw [one_mul] at hm
          exact hm
        have ha := add_le_add_left (3 * η) (3 / 64) 1 h3η
        have h67_eq : (1 : R) + 3 / 64 = 67 / 64 := by
          have h1eq : (1 : R) = 64 / 64 := by
            rw [div_eq_mul_inv, mul_inv_cancel 64 (ne_of_gt h64pos)]
          rw [h1eq]
          simp only [div_eq_mul_inv]
          rw [← right_distrib]
          have h64_3 : (64 : R) + 3 = 67 := nat_add_eq 64 3 67 (by decide)
          rw [h64_3]
        rw [h67_eq] at ha
        exact ha
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hr_true)
      simp only [div_eq_mul_inv] at hm ⊢
      have hsw : 67 * inv 64 * r_true = 67 * r_true * inv 64 := by ac_rfl
      rw [hsw] at hm
      exact le_trans _ _ _ hr_hi hm
    have hr2_hi : r * r ≤ ((67 * r_true) / 64) * ((67 * r_true) / 64) :=
      sq_le_sq_of_nonneg (le_of_lt hr_pos) h67_bound
    have hnorm_sym : normSq (c_hat - μ j') ≤ (15 * (ε * ε)) / 32 := by
      have hneg : c_hat - μ j' = -(μ j' - c_hat) := by
        change (⟨c_hat.re - (μ j').re, c_hat.im - (μ j').im⟩ : Cx R) =
               ⟨-((μ j').re - c_hat.re), -((μ j').im - c_hat.im)⟩
        have h1 : ∀ a b : R, a - b = -(b - a) := by
          intro a b; rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        rw [h1 c_hat.re _, h1 c_hat.im _]
      rw [hneg, normSq_neg]
      exact hdiff_hat
    have hmul := mul_le_mul hr2_hi hnorm_sym (normSq_nonneg _)
      (sq_nonneg ((67 * r_true) / 64))
    have hnum : (67335 : R) ≤ 131072 := natCast_le (by decide)
    have h131072pos : (0 : R) < 131072 := natCast_pos (by decide)
    have hfin := div_le_div_of_nonneg_right h131072pos
      (mul_le_mul_of_nonneg_right hnum (mul_nonneg _ _ hε2_nn (sq_nonneg r_true)))
    have hL_eq : ((67 * r_true) / 64) * ((67 * r_true) / 64) * ((15 * (ε * ε)) / 32) =
                 (67335 * ((ε * ε) * (r_true * r_true))) / 131072 := by
      have h67sq : (67 : R) * 67 = 4489 := nat_mul_eq 67 67 4489 (by decide)
      have h4489_15 : (4489 : R) * 15 = 67335 := nat_mul_eq 4489 15 67335 (by decide)
      have h67335 : (67 : R) * 67 * 15 = 67335 := by rw [h67sq, h4489_15]
      have h64sq : (64 : R) * 64 = 4096 := nat_mul_eq 64 64 4096 (by decide)
      have h4096_32 : (4096 : R) * 32 = 131072 := nat_mul_eq 4096 32 131072 (by decide)
      have h131072 : (64 : R) * 64 * 32 = 131072 := by rw [h64sq, h4096_32]
      simp only [div_eq_mul_inv]
      have hinv : inv (64 : R) * inv 64 * inv 32 = inv 131072 := by
        rw [inv_mul_inv h64pos h64pos, inv_mul_inv (mul_pos h64pos h64pos) h32pos, h131072]
      have hsw : (67 * r_true * inv 64) * (67 * r_true * inv 64) * (15 * (ε * ε) * inv 32) =
                 (67 * 67 * 15) * ((ε * ε) * (r_true * r_true)) * (inv 64 * inv 64 * inv 32) := by ac_rfl
      rw [hsw, h67335, hinv]
    have hR_eq : (131072 * ((ε * ε) * (r_true * r_true))) / 131072 = (ε * r_true) * (ε * r_true) := by
      rw [mul_div_cancel_pos h131072pos]
      ac_rfl
    rw [← hL_eq, hR_eq] at hfin
    exact le_trans _ _ _ hmul hfin

end GapFreeTheorem

-- ============================================================
-- Part 5: Rightmost Eigenvalue Separation Theorems
-- ============================================================

namespace RightmostTheorem

open OrderedField Cx

private theorem nat_mul_eq' {R : Type} [OrderedField R] (a b c : Nat) (h : a * b = c) :
    (natCast a : R) * natCast b = natCast c := by
  rw [← natCast_mul, h]

private theorem nat_add_eq' {R : Type} [OrderedField R] (a b c : Nat) (h : a + b = c) :
    (natCast a : R) + natCast b = natCast c := by
  rw [← natCast_add, h]

private theorem inv_mul_inv' {R : Type} [OrderedField R] {a b : R} (ha : 0 < a) (hb : 0 < b) :
    inv a * inv b = inv (a * b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hc : (inv a * inv b) * (a * b) = 1 := by
    have hsw : (inv a * inv b) * (a * b) = (a * inv a) * (b * inv b) := by ac_rfl
    rw [hsw, mul_inv_cancel a (ne_of_gt ha), mul_inv_cancel b (ne_of_gt hb), mul_one]
  have hd := congrArg (· * inv (a * b)) hc
  rw [mul_assoc, mul_inv_cancel (a * b) (ne_of_gt hab), mul_one, one_mul] at hd
  exact hd

private theorem cancel_common' {R : Type} [OrderedField R] {a b c : R} (hc : 0 < c) (hb : 0 < b) :
    (c * a) * inv (c * b) = a * inv b := by
  rw [← inv_mul_inv' hc hb]
  have hsw : (c * a) * (inv c * inv b) = (c * inv c) * (a * inv b) := by ac_rfl
  rw [hsw, mul_inv_cancel c (ne_of_gt hc), one_mul]

private theorem mul_div_cancel_pos' {R : Type} [OrderedField R] {a c : R} (hc : 0 < c) :
    (c * a) / c = a := by
  rw [div_eq_mul_inv, mul_comm c a, mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one]

/-- Shifting by M ≥ 10/ε embeds the unit disk into the shifted right half-plane
    so that modulus and real part agree within ε/18. -/
theorem rightmost_real_part_bound {R : Type} [OrderedField R] {M ε x y : R}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hM : 10 / ε ≤ M)
    (hxy : x * x + y * y ≤ 1) :
    0 ≤ M + x ∧
    (M + x) * (M + x) ≤ (M + x) * (M + x) + y * y ∧
    (M + x) * (M + x) + y * y ≤ (M + x + ε / 18) * (M + x + ε / 18) := by
  have hx2 : x * x ≤ 1 := by
    have h := add_le_add_left 0 (y * y) (x * x) (sq_nonneg y)
    rw [add_zero] at h
    exact le_trans _ _ _ h hxy
  have hy2 : y * y ≤ 1 := by
    have h := add_le_add_right (sq_nonneg x) (y * y)
    rw [zero_add] at h
    exact le_trans _ _ _ h hxy
  have hnx : -x ≤ 1 := by
    apply le_of_sq_le_sq zero_le_one
    rw [neg_mul_neg, one_mul]
    exact hx2
  have h1px_nn : 0 ≤ 1 + x := by
    have h := add_le_add_right hnx x
    rw [add_left_neg] at h
    exact h
  have hε_nn : 0 ≤ ε := le_of_lt hε_pos
  have h9pos : (0 : R) < 9 := natCast_pos (by decide)
  have h18pos : (0 : R) < 18 := natCast_pos (by decide)
  have hinv_ge1 : 1 ≤ 1 / ε := by
    have hm := mul_le_mul_of_nonneg_right hε_le (le_of_lt (inv_pos hε_pos))
    rw [mul_inv_cancel ε (ne_of_gt hε_pos), ← div_eq_mul_inv] at hm
    exact hm
  have h9_le_Mx : 9 / ε ≤ M + x := by
    have h91 : 9 / ε + 1 ≤ 9 / ε + 1 / ε := add_le_add_left 1 (1 / ε) (9 / ε) hinv_ge1
    have h91_eq : 9 / ε + 1 / ε = 10 / ε := by
      simp only [div_eq_mul_inv]
      rw [← right_distrib]
      have h9_1 : (9 : R) + 1 = 10 := nat_add_eq' 9 1 10 (by decide)
      rw [h9_1]
    rw [h91_eq] at h91
    have hle_M : 9 / ε + 1 ≤ M := le_trans _ _ _ h91 hM
    have hle_Mx : 9 / ε + 1 + 0 ≤ M + (1 + x) := add_le_add hle_M h1px_nn
    rw [add_zero] at hle_Mx
    have hle_Mx' := add_le_add_right hle_Mx (-1)
    have hL : 9 / ε + 1 + -1 = 9 / ε := by
      rw [add_assoc, add_right_neg, add_zero]
    have hR : M + (1 + x) + -1 = M + x := by
      have hsw : M + (1 + x) + -1 = (M + x) + (1 + -1) := by ac_rfl
      rw [hsw, add_right_neg, add_zero]
    rw [hL, hR] at hle_Mx'
    exact hle_Mx'
  have h9ε_nn : 0 ≤ 9 / ε := div_nonneg (natCast_nonneg 9) hε_pos
  have hMx_nn : 0 ≤ M + x := le_trans _ _ _ h9ε_nn h9_le_Mx
  have hε9_nn : 0 ≤ ε / 9 := div_nonneg hε_nn h9pos
  have h1_le_cross : 1 ≤ (ε / 9) * (M + x) := by
    have hm := mul_le_mul_of_nonneg_left h9_le_Mx hε9_nn
    have h1eq : (ε / 9) * (9 / ε) = 1 := by
      simp only [div_eq_mul_inv]
      have hsw : (ε * inv 9) * (9 * inv ε) = (ε * inv ε) * (9 * inv 9) := by ac_rfl
      rw [hsw, mul_inv_cancel ε (ne_of_gt hε_pos), mul_inv_cancel 9 (ne_of_gt h9pos), mul_one]
    rw [h1eq] at hm
    exact hm
  have hy_le_cross : y * y ≤ (ε / 9) * (M + x) := le_trans _ _ _ hy2 h1_le_cross
  refine ⟨hMx_nn, ?_, ?_⟩
  · have h := add_le_add_left 0 (y * y) ((M + x) * (M + x)) (sq_nonneg y)
    rw [add_zero] at h
    exact h
  · have hexp : (M + x + ε / 18) * (M + x + ε / 18) =
        (M + x) * (M + x) + (ε / 9) * (M + x) + (ε / 18) * (ε / 18) := by
      rw [right_distrib, left_distrib (M + x), left_distrib (ε / 18)]
      have h18_eq : (18 : R) = 2 * 9 := (nat_mul_eq' 2 9 18 (by decide)).symm
      have h2pos : (0 : R) < 2 := natCast_pos (by decide)
      have h2e : (M + x) * (ε / 18) + (ε / 18) * (M + x) = (ε / 9) * (M + x) := by
        rw [mul_comm (M + x) (ε / 18), two_mul_eq]
        have h2_18 : (2 : R) * (ε / 18) = ε / 9 := by
          simp only [div_eq_mul_inv]
          rw [h18_eq]
          have hc := cancel_common' (R := R) (a := (1 : R)) h2pos h9pos
          rw [mul_one, one_mul] at hc
          have hsw : 2 * (ε * inv (2 * 9)) = ε * (2 * inv (2 * 9)) := by ac_rfl
          rw [hsw, hc]
        rw [← mul_assoc, h2_18]
      have hsw : ((M + x) * (M + x) + (M + x) * (ε / 18)) + ((ε / 18) * (M + x) + (ε / 18) * (ε / 18)) =
                 (M + x) * (M + x) + ((M + x) * (ε / 18) + (ε / 18) * (M + x)) + (ε / 18) * (ε / 18) := by ac_rfl
      rw [hsw, h2e]
    rw [hexp]
    have h1 := add_le_add_left (y * y) ((ε / 9) * (M + x)) ((M + x) * (M + x)) hy_le_cross
    have h2 := add_le_add_left 0 ((ε / 18) * (ε / 18)) ((M + x) * (M + x) + (ε / 9) * (M + x)) (sq_nonneg _)
    rw [add_zero] at h2
    exact le_trans _ _ _ h1 h2
where
  two_mul_eq (u : R) : u + u = 2 * u := by
    have h2 : (2 : R) = 1 + 1 := rfl
    rw [h2, right_distrib, one_mul]

/-- Quadratic shift separation bound for the vertical imaginary-part search:
    if |(16 + dx² - dy²) + i(2 dx dy)| ≥ 16 - (3/20)ε², |dx| ≤ (2/5)ε, and |dy| ≤ 2,
    then dx² + dy² ≤ (173/300)ε². -/
theorem rightmost_quadratic_separation {R : Type} [OrderedField R] {ε dx dy : R}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hdx : dx * dx ≤ ((2 * ε) / 5) * ((2 * ε) / 5))
    (hdy : dy * dy ≤ 4)
    (hsep : (16 - (3 * (ε * ε)) / 20) * (16 - (3 * (ε * ε)) / 20) ≤
            normSq (⟨16 + dx * dx - dy * dy, 2 * dx * dy⟩ : Cx R)) :
    dx * dx + dy * dy ≤ (173 * (ε * ε)) / 300 := by
  have h5pos : (0 : R) < 5 := natCast_pos (by decide)
  have h20pos : (0 : R) < 20 := natCast_pos (by decide)
  have h25pos : (0 : R) < 25 := natCast_pos (by decide)
  have h28pos : (0 : R) < 28 := natCast_pos (by decide)
  have h140pos : (0 : R) < 140 := natCast_pos (by decide)
  have h300pos : (0 : R) < 300 := natCast_pos (by decide)
  have h625pos : (0 : R) < 625 := natCast_pos (by decide)
  have h700pos : (0 : R) < 700 := natCast_pos (by decide)
  have hε_nn : 0 ≤ ε := le_of_lt hε_pos
  have hε2_nn : 0 ≤ ε * ε := sq_nonneg ε
  have hε2_le1 : ε * ε ≤ 1 := by
    have h := mul_le_mul hε_le hε_le hε_nn zero_le_one
    rw [mul_one] at h; exact h
  have hdx_nn : 0 ≤ dx * dx := sq_nonneg dx
  have hdy_nn : 0 ≤ dy * dy := sq_nonneg dy
  -- Step 1: dx^2 ≤ 4 * ε^2 / 25
  have hdx_bound : dx * dx ≤ (4 * (ε * ε)) / 25 := by
    have hrhs : ((2 * ε) / 5) * ((2 * ε) / 5) = (4 * (ε * ε)) / 25 := by
      have h4_eq : (2 : R) * 2 = 4 := nat_mul_eq' 2 2 4 (by decide)
      have h25_eq : (5 : R) * 5 = 25 := nat_mul_eq' 5 5 25 (by decide)
      simp only [div_eq_mul_inv]
      have hsw : (2 * ε * inv 5) * (2 * ε * inv 5) = (2 * 2) * (ε * ε) * (inv 5 * inv 5) := by ac_rfl
      rw [hsw, h4_eq, inv_mul_inv' h5pos h5pos, h25_eq]
    rw [hrhs] at hdx
    exact hdx
  -- Step 2: Exact algebraic identity for normSq
  have hid : normSq (⟨16 + dx * dx - dy * dy, 2 * dx * dy⟩ : Cx R) =
      (16 - dy * dy) * (16 - dy * dy) + 2 * (16 + dy * dy) * (dx * dx) + (dx * dx) * (dx * dx) := by
    change (16 + dx * dx - dy * dy) * (16 + dx * dx - dy * dy) + (2 * dx * dy) * (2 * dx * dy) = _
    have hre_eq : (16 : R) + dx * dx - dy * dy = (16 - dy * dy) + dx * dx := by
      simp only [sub_eq_add_neg]; ac_rfl
    have him_eq : (2 * dx * dy) * (2 * dx * dy) = 4 * (dy * dy) * (dx * dx) := by
      have h4_eq : (2 : R) * 2 = 4 := nat_mul_eq' 2 2 4 (by decide)
      have hsw : (2 * dx * dy) * (2 * dx * dy) = (2 * 2) * (dy * dy) * (dx * dx) := by ac_rfl
      rw [hsw, h4_eq]
    have hsq_exp : ((16 - dy * dy) + dx * dx) * ((16 - dy * dy) + dx * dx) =
        (16 - dy * dy) * (16 - dy * dy) + 2 * (16 - dy * dy) * (dx * dx) + (dx * dx) * (dx * dx) := by
      rw [right_distrib, left_distrib, left_distrib]
      have h2_eq : 2 * (16 - dy * dy) * (dx * dx) =
          (16 - dy * dy) * (dx * dx) + (16 - dy * dy) * (dx * dx) := by
        have h2 : (2 : R) = 1 + 1 := rfl
        rw [h2, right_distrib, one_mul, right_distrib]
      rw [h2_eq]
      ac_rfl
    have hcross : 2 * (16 - dy * dy) * (dx * dx) + 4 * (dy * dy) * (dx * dx) =
        2 * (16 + dy * dy) * (dx * dx) := by
      have h2eq : (2 : R) = 1 + 1 := rfl
      have h4eq : (4 : R) = 2 + 2 := (nat_add_eq' 2 2 4 (by decide)).symm
      rw [sub_eq_add_neg, left_distrib, mul_neg, right_distrib, h4eq, right_distrib, right_distrib]
      have hsw : (2 * 16 * (dx * dx) + -(2 * (dy * dy)) * (dx * dx)) +
                   (2 * (dy * dy) * (dx * dx) + 2 * (dy * dy) * (dx * dx)) =
                 (2 * 16 * (dx * dx) + 2 * (dy * dy) * (dx * dx)) +
                   (-(2 * (dy * dy) * (dx * dx)) + 2 * (dy * dy) * (dx * dx)) := by
        rw [neg_mul]; ac_rfl
      rw [hsw, add_left_neg, add_zero, left_distrib, right_distrib]
    rw [hre_eq, hsq_exp, him_eq]
    have hsw : ((16 - dy * dy) * (16 - dy * dy) + 2 * (16 - dy * dy) * (dx * dx) + (dx * dx) * (dx * dx)) +
                 4 * (dy * dy) * (dx * dx) =
               (16 - dy * dy) * (16 - dy * dy) +
                 (2 * (16 - dy * dy) * (dx * dx) + 4 * (dy * dy) * (dx * dx)) +
                 (dx * dx) * (dx * dx) := by ac_rfl
    rw [hsw, hcross]
  -- Step 3: Upper bound normSq ≤ (16 - dy^2)^2 + (33 * ε^2) / 5
  have hnorm_hi : normSq (⟨16 + dx * dx - dy * dy, 2 * dx * dy⟩ : Cx R) ≤
      (16 - dy * dy) * (16 - dy * dy) + (33 * (ε * ε)) / 5 := by
    rw [hid]
    have hterm1 : 2 * (16 + dy * dy) * (dx * dx) ≤ (32 * (ε * ε)) / 5 := by
      have h20 : (16 : R) + dy * dy ≤ 20 := by
        have h := add_le_add_left (dy * dy) 4 16 hdy
        have h16_4 : (16 : R) + 4 = 20 := nat_add_eq' 16 4 20 (by decide)
        rw [h16_4] at h; exact h
      have h16dy_nn : 0 ≤ 16 + dy * dy := by
        rw [← add_zero (0 : R)]
        exact add_le_add (natCast_nonneg 16) hdy_nn
      have h40 : 2 * (16 + dy * dy) ≤ 40 := by
        have hm : 2 * (16 + dy * dy) ≤ 2 * 20 := mul_le_mul_of_nonneg_left h20 (natCast_nonneg 2)
        have h2_20 : (2 : R) * 20 = 40 := nat_mul_eq' 2 20 40 (by decide)
        rw [h2_20] at hm; exact hm
      have h40_nn : 0 ≤ 2 * (16 + dy * dy) := mul_nonneg _ _ (natCast_nonneg 2) h16dy_nn
      have hprod := mul_le_mul h40 hdx_bound hdx_nn (natCast_nonneg 40)
      have h40_eq : 40 * ((4 * (ε * ε)) / 25) = (32 * (ε * ε)) / 5 := by
        have h5_8 : (40 : R) = 5 * 8 := (nat_mul_eq' 5 8 40 (by decide)).symm
        have h5_5 : (25 : R) = 5 * 5 := (nat_mul_eq' 5 5 25 (by decide)).symm
        have h8_4 : (8 : R) * 4 = 32 := nat_mul_eq' 8 4 32 (by decide)
        simp only [div_eq_mul_inv]
        rw [h5_8, h5_5]
        have hc := cancel_common' (R := R) (a := (1 : R)) h5pos h5pos
        rw [mul_one, one_mul] at hc
        have hsw : (5 * 8) * (4 * (ε * ε) * inv (5 * 5)) = (8 * 4) * (ε * ε) * (5 * inv (5 * 5)) := by ac_rfl
        rw [hsw, h8_4, hc]
      rw [h40_eq] at hprod
      exact hprod
    have hterm2 : (dx * dx) * (dx * dx) ≤ (16 * (ε * ε)) / 625 := by
      have hsq := sq_le_sq_of_nonneg hdx_nn hdx_bound
      have hL : ((4 * (ε * ε)) / 25) * ((4 * (ε * ε)) / 25) = (16 * ((ε * ε) * (ε * ε))) / 625 := by
        have h4_4 : (4 : R) * 4 = 16 := nat_mul_eq' 4 4 16 (by decide)
        have h25_25 : (25 : R) * 25 = 625 := nat_mul_eq' 25 25 625 (by decide)
        simp only [div_eq_mul_inv]
        have hsw : (4 * (ε * ε) * inv 25) * (4 * (ε * ε) * inv 25) =
            (4 * 4) * ((ε * ε) * (ε * ε)) * (inv 25 * inv 25) := by ac_rfl
        rw [hsw, h4_4, inv_mul_inv' h25pos h25pos, h25_25]
      have hε4 : (ε * ε) * (ε * ε) ≤ ε * ε := by
        have hm := mul_le_mul_of_nonneg_right hε2_le1 hε2_nn
        rw [one_mul] at hm; exact hm
      have h16_625 := div_le_div_of_nonneg_right h625pos (mul_le_mul_of_nonneg_left hε4 (natCast_nonneg 16))
      rw [hL] at hsq
      exact le_trans _ _ _ hsq h16_625
    have hsum12 : 2 * (16 + dy * dy) * (dx * dx) + (dx * dx) * (dx * dx) ≤ (33 * (ε * ε)) / 5 := by
      have ha := add_le_add hterm1 hterm2
      have h32_625 : (32 * (ε * ε)) / 5 = (4000 * (ε * ε)) / 625 := by
        have h125pos : (0 : R) < 125 := natCast_pos (by decide)
        have h4000_eq : (4000 : R) = 125 * 32 := (nat_mul_eq' 125 32 4000 (by decide)).symm
        have h625_eq : (625 : R) = 125 * 5 := (nat_mul_eq' 125 5 625 (by decide)).symm
        simp only [div_eq_mul_inv]
        rw [h4000_eq, h625_eq]
        have hc := cancel_common' (R := R) (a := (1 : R)) h125pos h5pos
        rw [mul_one, one_mul] at hc
        have hsw : (125 * 32) * (ε * ε) * inv (125 * 5) = 32 * (ε * ε) * (125 * inv (125 * 5)) := by ac_rfl
        rw [hsw, hc]
      have hadd_eq : (32 * (ε * ε)) / 5 + (16 * (ε * ε)) / 625 = (4016 * (ε * ε)) / 625 := by
        rw [h32_625]
        simp only [div_eq_mul_inv]
        rw [← right_distrib, ← right_distrib]
        have h4016 : (4000 : R) + 16 = 4016 := nat_add_eq' 4000 16 4016 (by decide)
        rw [h4016]
      have h4016_le : (4016 * (ε * ε)) / 625 ≤ (4125 * (ε * ε)) / 625 :=
        div_le_div_of_nonneg_right h625pos (mul_le_mul_of_nonneg_right (natCast_le (by decide : 4016 ≤ 4125)) hε2_nn)
      have h4125_eq : (4125 * (ε * ε)) / 625 = (33 * (ε * ε)) / 5 := by
        have h125pos : (0 : R) < 125 := natCast_pos (by decide)
        have h4125_eq' : (4125 : R) = 125 * 33 := (nat_mul_eq' 125 33 4125 (by decide)).symm
        have h625_eq : (625 : R) = 125 * 5 := (nat_mul_eq' 125 5 625 (by decide)).symm
        simp only [div_eq_mul_inv]
        rw [h4125_eq', h625_eq]
        have hc := cancel_common' (R := R) (a := (1 : R)) h125pos h5pos
        rw [mul_one, one_mul] at hc
        have hsw : (125 * 33) * (ε * ε) * inv (125 * 5) = 33 * (ε * ε) * (125 * inv (125 * 5)) := by ac_rfl
        rw [hsw, hc]
      rw [hadd_eq] at ha
      rw [h4125_eq] at h4016_le
      exact le_trans _ _ _ ha h4016_le
    have hsw : (16 - dy * dy) * (16 - dy * dy) + 2 * (16 + dy * dy) * (dx * dx) + (dx * dx) * (dx * dx) =
        (16 - dy * dy) * (16 - dy * dy) + (2 * (16 + dy * dy) * (dx * dx) + (dx * dx) * (dx * dx)) := by ac_rfl
    rw [hsw]
    exact add_le_add_left _ _ ((16 - dy * dy) * (16 - dy * dy)) hsum12
  -- Step 4: Lower bound 256 - (24 * ε^2) / 5 ≤ (16 - (3 * ε^2) / 20)^2
  have hsep_lo : 256 - (24 * (ε * ε)) / 5 ≤
      (16 - (3 * (ε * ε)) / 20) * (16 - (3 * (ε * ε)) / 20) := by
    let t := (3 * (ε * ε)) / 20
    have h16_sq : (16 : R) * 16 = 256 := nat_mul_eq' 16 16 256 (by decide)
    have h32_eq : (16 : R) + 16 = 32 := nat_add_eq' 16 16 32 (by decide)
    have h32t : 32 * t = (24 * (ε * ε)) / 5 := by
      dsimp only [t]
      have h4pos : (0 : R) < 4 := natCast_pos (by decide)
      have h4_8 : (32 : R) = 4 * 8 := (nat_mul_eq' 4 8 32 (by decide)).symm
      have h4_5 : (20 : R) = 4 * 5 := (nat_mul_eq' 4 5 20 (by decide)).symm
      have h8_3 : (8 : R) * 3 = 24 := nat_mul_eq' 8 3 24 (by decide)
      simp only [div_eq_mul_inv]
      rw [h4_8, h4_5]
      have hc := cancel_common' (R := R) (a := (1 : R)) h4pos h5pos
      rw [mul_one, one_mul] at hc
      have hsw : (4 * 8) * (3 * (ε * ε) * inv (4 * 5)) = (8 * 3) * (ε * ε) * (4 * inv (4 * 5)) := by ac_rfl
      rw [hsw, h8_3, hc]
    have hexp : (16 - t) * (16 - t) = (256 - (24 * (ε * ε)) / 5) + t * t := by
      simp only [sub_eq_add_neg, right_distrib, left_distrib, neg_mul, mul_neg, neg_add, neg_neg]
      rw [h16_sq]
      have hcross : -(16 * t) + -(t * 16) = -((24 * (ε * ε)) / 5) := by
        rw [mul_comm t 16, ← neg_add, ← right_distrib, h32_eq, h32t]
      have hsw : 256 + -(t * 16) + (-(16 * t) + t * t) = (256 + (-(16 * t) + -(t * 16))) + t * t := by ac_rfl
      rw [hsw, hcross]
    rw [hexp]
    have hle := add_le_add_left 0 (t * t) (256 - (24 * (ε * ε)) / 5) (sq_nonneg t)
    rw [add_zero] at hle
    exact hle
  -- Step 5: Upper bound (16 - dy^2)^2 ≤ 256 - 28 * dy^2
  have h16mc_hi : (16 - dy * dy) * (16 - dy * dy) ≤ 256 - 28 * (dy * dy) := by
    let c := dy * dy
    have h16_sq : (16 : R) * 16 = 256 := nat_mul_eq' 16 16 256 (by decide)
    have h32_eq : (16 : R) + 16 = 32 := nat_add_eq' 16 16 32 (by decide)
    have h28_4 : (32 : R) = 28 + 4 := (nat_add_eq' 28 4 32 (by decide)).symm
    have h4c : c * c ≤ 4 * c := mul_le_mul_of_nonneg_right hdy hdy_nn
    have hexp : (16 - c) * (16 - c) = (256 - 28 * c) + (-(4 * c) + c * c) := by
      simp only [sub_eq_add_neg, right_distrib, left_distrib, neg_mul, mul_neg, neg_add, neg_neg]
      rw [h16_sq]
      have h32c : -(16 * c) + -(c * 16) = -(28 * c) + -(4 * c) := by
        rw [mul_comm c 16, ← neg_add, ← right_distrib, h32_eq, h28_4, right_distrib, neg_add]
      have hsw : 256 + -(c * 16) + (-(16 * c) + c * c) =
                 (256 + (-(16 * c) + -(c * 16))) + c * c := by ac_rfl
      rw [hsw, h32c]; ac_rfl
    have hnonpos : -(4 * c) + c * c ≤ 0 := by
      have ha := add_le_add_left (c * c) (4 * c) (-(4 * c)) h4c
      rw [add_left_neg] at ha
      exact ha
    rw [hexp]
    have ha := add_le_add_left (-(4 * c) + c * c) 0 (256 - 28 * c) hnonpos
    rw [add_zero] at ha
    exact ha
  -- Step 6: Combine to obtain dy^2 ≤ (57 * ε^2) / 140
  have hdy_bound : dy * dy ≤ (57 * (ε * ε)) / 140 := by
    have hchain := le_trans _ _ _ hsep_lo (le_trans _ _ _ hsep hnorm_hi)
    have hchain2 := le_trans _ _ _ hchain (add_le_add_right h16mc_hi ((33 * (ε * ε)) / 5))
    have hsh := add_le_add_right hchain2 (28 * (dy * dy) + (24 * (ε * ε)) / 5 + -256)
    have hL : (256 - (24 * (ε * ε)) / 5) + (28 * (dy * dy) + (24 * (ε * ε)) / 5 + -256) =
        28 * (dy * dy) := by
      rw [sub_eq_add_neg]
      have hsw : (256 + -((24 * (ε * ε)) / 5)) + (28 * (dy * dy) + (24 * (ε * ε)) / 5 + -256) =
                 28 * (dy * dy) + (256 + -256) + ((24 * (ε * ε)) / 5 + -((24 * (ε * ε)) / 5)) := by ac_rfl
      rw [hsw, add_right_neg, add_right_neg, add_zero, add_zero]
    have hR : ((256 - 28 * (dy * dy)) + (33 * (ε * ε)) / 5) +
                (28 * (dy * dy) + (24 * (ε * ε)) / 5 + -256) =
              (57 * (ε * ε)) / 5 := by
      rw [sub_eq_add_neg]
      have h57_eq : (33 : R) + 24 = 57 := nat_add_eq' 33 24 57 (by decide)
      have hsum : (33 * (ε * ε)) / 5 + (24 * (ε * ε)) / 5 = (57 * (ε * ε)) / 5 := by
        simp only [div_eq_mul_inv]
        rw [← right_distrib, ← right_distrib, h57_eq]
      have hsw : ((256 + -(28 * (dy * dy))) + (33 * (ε * ε)) / 5) +
                   (28 * (dy * dy) + (24 * (ε * ε)) / 5 + -256) =
                 ((33 * (ε * ε)) / 5 + (24 * (ε * ε)) / 5) +
                   (256 + -256) + (28 * (dy * dy) + -(28 * (dy * dy))) := by ac_rfl
      rw [hsw, add_right_neg, add_right_neg, add_zero, add_zero, hsum]
    rw [hL, hR] at hsh
    have hdiv := div_le_div_of_nonneg_right h28pos hsh
    rw [mul_div_cancel_pos' h28pos] at hdiv
    have h140_eq : ((57 * (ε * ε)) / 5) / 28 = (57 * (ε * ε)) / 140 := by
      have h5_28 : (5 : R) * 28 = 140 := nat_mul_eq' 5 28 140 (by decide)
      simp only [div_eq_mul_inv]
      rw [mul_assoc, inv_mul_inv' h5pos h28pos, h5_28]
    rw [h140_eq] at hdiv
    exact hdiv
  -- Step 7: Add dx^2 + dy^2 ≤ (397 * ε^2) / 700 ≤ (173 * ε^2) / 300
  have hsum := add_le_add hdx_bound hdy_bound
  have hsum_eq : (4 * (ε * ε)) / 25 + (57 * (ε * ε)) / 140 = (397 * (ε * ε)) / 700 := by
    have h112_eq : (4 * (ε * ε)) / 25 = (112 * (ε * ε)) / 700 := by
      have h28_4 : (28 : R) * 4 = 112 := nat_mul_eq' 28 4 112 (by decide)
      have h28_25 : (28 : R) * 25 = 700 := nat_mul_eq' 28 25 700 (by decide)
      simp only [div_eq_mul_inv]
      have hsw : 112 * (ε * ε) * inv 700 = (28 * 4) * (ε * ε) * inv (28 * 25) := by
        rw [h28_4, h28_25]
      rw [hsw]
      have hc := cancel_common' (R := R) (a := (1 : R)) h28pos h25pos
      rw [mul_one, one_mul] at hc
      have hsw2 : (28 * 4) * (ε * ε) * inv (28 * 25) = 4 * (ε * ε) * (28 * inv (28 * 25)) := by ac_rfl
      rw [hsw2, hc]
    have h285_eq : (57 * (ε * ε)) / 140 = (285 * (ε * ε)) / 700 := by
      have h5_57 : (5 : R) * 57 = 285 := nat_mul_eq' 5 57 285 (by decide)
      have h5_140 : (5 : R) * 140 = 700 := nat_mul_eq' 5 140 700 (by decide)
      simp only [div_eq_mul_inv]
      have hsw : 285 * (ε * ε) * inv 700 = (5 * 57) * (ε * ε) * inv (5 * 140) := by
        rw [h5_57, h5_140]
      rw [hsw]
      have hc := cancel_common' (R := R) (a := (1 : R)) h5pos h140pos
      rw [mul_one, one_mul] at hc
      have hsw2 : (5 * 57) * (ε * ε) * inv (5 * 140) = 57 * (ε * ε) * (5 * inv (5 * 140)) := by ac_rfl
      rw [hsw2, hc]
    rw [h112_eq, h285_eq]
    simp only [div_eq_mul_inv]
    rw [← right_distrib, ← right_distrib]
    have h397 : (112 : R) + 285 = 397 := nat_add_eq' 112 285 397 (by decide)
    rw [h397]
  have hfin_le : (397 * (ε * ε)) / 700 ≤ (173 * (ε * ε)) / 300 := by
    have h210kpos : (0 : R) < 210000 := natCast_pos (by decide)
    have h119_121 : (119100 : R) ≤ 121100 := natCast_le (by decide)
    have hm := div_le_div_of_nonneg_right h210kpos (mul_le_mul_of_nonneg_right h119_121 hε2_nn)
    have hL : (119100 * (ε * ε)) / 210000 = (397 * (ε * ε)) / 700 := by
      have h397_300 : (119100 : R) = 300 * 397 := (nat_mul_eq' 300 397 119100 (by decide)).symm
      have h210k_eq : (210000 : R) = 300 * 700 := (nat_mul_eq' 300 700 210000 (by decide)).symm
      simp only [div_eq_mul_inv]
      rw [h397_300, h210k_eq]
      have hc := cancel_common' (R := R) (a := (1 : R)) h300pos h700pos
      rw [mul_one, one_mul] at hc
      have hsw : (300 * 397) * (ε * ε) * inv (300 * 700) = 397 * (ε * ε) * (300 * inv (300 * 700)) := by ac_rfl
      rw [hsw, hc]
    have hR : (121100 * (ε * ε)) / 210000 = (173 * (ε * ε)) / 300 := by
      have h173_700 : (121100 : R) = 700 * 173 := (nat_mul_eq' 700 173 121100 (by decide)).symm
      have h210k_eq : (210000 : R) = 700 * 300 := (nat_mul_eq' 700 300 210000 (by decide)).symm
      simp only [div_eq_mul_inv]
      rw [h173_700, h210k_eq]
      have hc := cancel_common' (R := R) (a := (1 : R)) h700pos h300pos
      rw [mul_one, one_mul] at hc
      have hsw : (700 * 173) * (ε * ε) * inv (700 * 300) = 173 * (ε * ε) * (700 * inv (700 * 300)) := by ac_rfl
      rw [hsw, hc]
    rw [hL, hR] at hm
    exact hm
  rw [hsum_eq] at hsum
  exact le_trans _ _ _ hsum hfin_le

end RightmostTheorem

-- ============================================================
-- Part 6: Concrete OrderedField Instance (MyRat) & Axiom Audit
-- ============================================================

namespace ConcreteInstance

private instance : Std.Associative (α := Int) (· + ·) := ⟨Int.add_assoc⟩
private instance : Std.Commutative (α := Int) (· + ·) := ⟨Int.add_comm⟩
private instance : Std.Associative (α := Int) (· * ·) := ⟨Int.mul_assoc⟩
private instance : Std.Commutative (α := Int) (· * ·) := ⟨Int.mul_comm⟩

structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def PreRat.denI (a : PreRat) : Int := (a.den : Int)

theorem PreRat.denI_pos (a : PreRat) : 0 < a.denI := by
  dsimp [PreRat.denI]; have := a.den_pos; omega

theorem PreRat.denI_nonneg (a : PreRat) : 0 ≤ a.denI :=
  Int.le_of_lt a.denI_pos

theorem PreRat.denI_ne_zero (a : PreRat) : a.denI ≠ 0 := by
  have := a.denI_pos; omega

def preEq (a b : PreRat) : Prop := a.num * b.denI = b.num * a.denI

private theorem int_eq_of_mul_eq_mul_right {x y k : Int} (hk : k ≠ 0) (h : x * k = y * k) : x = y := by
  have h1 : (x - y) * k = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h1 with hxy | hk0
  · omega
  · exact absurd hk0 hk

private theorem preEq_refl (a : PreRat) : preEq a a := rfl

private theorem preEq_symm {a b : PreRat} (h : preEq a b) : preEq b a := h.symm

private theorem preEq_trans {a b c : PreRat} (hab : preEq a b) (hbc : preEq b c) : preEq a c := by
  have h1 : (a.num * c.denI) * b.denI = (c.num * a.denI) * b.denI := by
    have hsw1 : (a.num * c.denI) * b.denI = (a.num * b.denI) * c.denI := by ac_rfl
    have hsw2 : (b.num * a.denI) * c.denI = (b.num * c.denI) * a.denI := by ac_rfl
    have hsw3 : (c.num * b.denI) * a.denI = (c.num * a.denI) * b.denI := by ac_rfl
    rw [hsw1, hab, hsw2, hbc, hsw3]
  exact int_eq_of_mul_eq_mul_right b.denI_ne_zero h1

instance preSetoid : Setoid PreRat where
  r := preEq
  iseqv := ⟨preEq_refl, preEq_symm, preEq_trans⟩

abbrev MyRat := Quotient preSetoid

private def preZero : PreRat := ⟨0, 1, by decide⟩
private def preOne : PreRat := ⟨1, 1, by decide⟩

private def preAdd (a b : PreRat) : PreRat :=
  ⟨a.num * b.denI + b.num * a.denI, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def preNeg (a : PreRat) : PreRat :=
  ⟨-a.num, a.den, a.den_pos⟩

private def preMul (a b : PreRat) : PreRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def preInv (a : PreRat) : PreRat :=
  if _hpos : 0 < a.num then
    ⟨a.denI, a.num.toNat, by omega⟩
  else if _hneg : a.num < 0 then
    ⟨-a.denI, (-a.num).toNat, by omega⟩
  else
    preZero

private def preLe (a b : PreRat) : Prop :=
  a.num * b.denI ≤ b.num * a.denI

private theorem preZero_num : preZero.num = 0 := rfl
private theorem preZero_denI : preZero.denI = 1 := rfl
private theorem preOne_num : preOne.num = 1 := rfl
private theorem preOne_denI : preOne.denI = 1 := rfl
private theorem preAdd_num (a b : PreRat) : (preAdd a b).num = a.num * b.denI + b.num * a.denI := rfl
private theorem preAdd_denI (a b : PreRat) : (preAdd a b).denI = a.denI * b.denI :=
  Int.natCast_mul a.den b.den
private theorem preNeg_num (a : PreRat) : (preNeg a).num = -a.num := rfl
private theorem preNeg_denI (a : PreRat) : (preNeg a).denI = a.denI := rfl
private theorem preMul_num (a b : PreRat) : (preMul a b).num = a.num * b.num := rfl
private theorem preMul_denI (a b : PreRat) : (preMul a b).denI = a.denI * b.denI :=
  Int.natCast_mul a.den b.den

private theorem preInv_pos (a : PreRat) (h : 0 < a.num) :
    preInv a = ⟨a.denI, a.num.toNat, by omega⟩ := by
  dsimp [preInv]
  split <;> first | rfl | omega

private theorem preInv_neg (a : PreRat) (h : a.num < 0) :
    preInv a = ⟨-a.denI, (-a.num).toNat, by omega⟩ := by
  dsimp [preInv]
  split
  · omega
  · rfl

private theorem preInv_zero (a : PreRat) (h : a.num = 0) :
    preInv a = preZero := by
  dsimp [preInv]
  split
  · omega
  · split <;> first | rfl | omega

private theorem preAdd_respects {a a' b b' : PreRat} (ha : preEq a a') (hb : preEq b b') :
    preEq (preAdd a b) (preAdd a' b') := by
  dsimp [preEq] at *
  rw [preAdd_num, preAdd_denI, preAdd_num, preAdd_denI, Int.add_mul, Int.add_mul]
  have h1 : (a.num * b.denI) * (a'.denI * b'.denI) = (a'.num * b'.denI) * (a.denI * b.denI) := by
    have hsw1 : (a.num * b.denI) * (a'.denI * b'.denI) = (a.num * a'.denI) * (b.denI * b'.denI) := by ac_rfl
    have hsw2 : (a'.num * a.denI) * (b.denI * b'.denI) = (a'.num * b'.denI) * (a.denI * b.denI) := by ac_rfl
    rw [hsw1, ha, hsw2]
  have h2 : (b.num * a.denI) * (a'.denI * b'.denI) = (b'.num * a'.denI) * (a.denI * b.denI) := by
    have hsw1 : (b.num * a.denI) * (a'.denI * b'.denI) = (b.num * b'.denI) * (a.denI * a'.denI) := by ac_rfl
    have hsw2 : (b'.num * b.denI) * (a.denI * a'.denI) = (b'.num * a'.denI) * (a.denI * b.denI) := by ac_rfl
    rw [hsw1, hb, hsw2]
  rw [h1, h2]

private theorem preNeg_respects {a a' : PreRat} (ha : preEq a a') :
    preEq (preNeg a) (preNeg a') := by
  dsimp [preEq] at *
  rw [preNeg_num, preNeg_denI, preNeg_num, preNeg_denI, Int.neg_mul, Int.neg_mul, ha]

private theorem preMul_respects {a a' b b' : PreRat} (ha : preEq a a') (hb : preEq b b') :
    preEq (preMul a b) (preMul a' b') := by
  dsimp [preEq] at *
  rw [preMul_num, preMul_denI, preMul_num, preMul_denI]
  have hsw1 : (a.num * b.num) * (a'.denI * b'.denI) = (a.num * a'.denI) * (b.num * b'.denI) := by ac_rfl
  have hsw2 : (a'.num * a.denI) * (b'.num * b.denI) = (a'.num * b'.num) * (a.denI * b.denI) := by ac_rfl
  rw [hsw1, ha, hb, hsw2]

private theorem preInv_respects {a b : PreRat} (hab : preEq a b) :
    preEq (preInv a) (preInv b) := by
  have ha_pos := a.denI_pos
  have hb_pos := b.denI_pos
  dsimp [preEq] at hab
  by_cases hpa : 0 < a.num
  · have hpb : 0 < b.num := by
      rcases Int.le_total b.num 0 with hb0 | hb0
      · have hL : 0 < a.num * b.denI := Int.mul_pos hpa hb_pos
        have hR : b.num * a.denI ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hb0 a.denI_nonneg
        omega
      · by_cases hbz : b.num = 0
        · have hL : 0 < a.num * b.denI := Int.mul_pos hpa hb_pos
          rw [hbz, Int.zero_mul] at hab
          omega
        · omega
    rw [preInv_pos a hpa, preInv_pos b hpb]
    dsimp [preEq, PreRat.denI] at *
    have hna : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt hpa)
    have hnb : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hpb)
    rw [hna, hnb, Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
    exact hab.symm
  · by_cases hna : a.num < 0
    · have hnb : b.num < 0 := by
        rcases Int.le_total 0 b.num with hb0 | hb0
        · have hL : a.num * b.denI < 0 := Int.mul_neg_of_neg_of_pos hna hb_pos
          have hR : 0 ≤ b.num * a.denI := Int.mul_nonneg hb0 a.denI_nonneg
          omega
        · by_cases hbz : b.num = 0
          · have hL : a.num * b.denI < 0 := Int.mul_neg_of_neg_of_pos hna hb_pos
            rw [hbz, Int.zero_mul] at hab
            omega
          · omega
      rw [preInv_neg a hna, preInv_neg b hnb]
      dsimp [preEq, PreRat.denI] at *
      have hna' : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
      have hnb' : ((-b.num).toNat : Int) = -b.num := Int.toNat_of_nonneg (by omega)
      rw [hna', hnb', Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
      exact hab.symm
    · have haz : a.num = 0 := by omega
      have hbz : b.num = 0 := by
        rw [haz, Int.zero_mul] at hab
        rcases Int.mul_eq_zero.mp hab.symm with h | h
        · exact h
        · exact absurd h a.denI_ne_zero
      rw [preInv_zero a haz, preInv_zero b hbz]
      rfl

private theorem preLe_respects {a a' b b' : PreRat} (ha : preEq a a') (hb : preEq b b') :
    preLe a b = preLe a' b' := by
  apply propext
  dsimp [preLe, preEq] at *
  have imp : ∀ {x x' y y' : PreRat}, preEq x x' → preEq y y' →
      x.num * y.denI ≤ y.num * x.denI → x'.num * y'.denI ≤ y'.num * x'.denI := by
    intro x x' y y' hx hy hxy
    have hmul : (x'.num * y'.denI) * (x.denI * y.denI) ≤ (y'.num * x'.denI) * (x.denI * y.denI) := by
      have hL1 : (x'.num * y'.denI) * (x.denI * y.denI) =
                 (x'.num * x.denI) * (y.denI * y'.denI) := by ac_rfl
      have hL2 : (x.num * x'.denI) * (y.denI * y'.denI) =
                 (x.num * y.denI) * (x'.denI * y'.denI) := by ac_rfl
      have hR1 : (y'.num * x'.denI) * (x.denI * y.denI) =
                 (y'.num * y.denI) * (x'.denI * x.denI) := by ac_rfl
      have hR2 : (y.num * y'.denI) * (x'.denI * x.denI) =
                 (y.num * x.denI) * (x'.denI * y'.denI) := by ac_rfl
      rw [hL1, hx.symm, hL2, hR1, hy.symm, hR2]
      exact Int.mul_le_mul_of_nonneg_right hxy (Int.mul_nonneg x'.denI_nonneg y'.denI_nonneg)
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos x.denI_pos y.denI_pos)
  exact ⟨imp ha hb, imp ha.symm hb.symm⟩

def myZero : MyRat := Quotient.mk preSetoid preZero
def myOne : MyRat := Quotient.mk preSetoid preOne
def myAdd : MyRat → MyRat → MyRat := Quotient.lift₂ (fun a b => Quotient.mk preSetoid (preAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (preAdd_respects ha hb))
def myNeg : MyRat → MyRat := Quotient.lift (fun a => Quotient.mk preSetoid (preNeg a)) (fun _ _ ha => Quotient.sound (preNeg_respects ha))
def myMul : MyRat → MyRat → MyRat := Quotient.lift₂ (fun a b => Quotient.mk preSetoid (preMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (preMul_respects ha hb))
def myInv : MyRat → MyRat := Quotient.lift (fun a => Quotient.mk preSetoid (preInv a)) (fun _ _ ha => Quotient.sound (preInv_respects ha))
def mySub (x y : MyRat) : MyRat := myAdd x (myNeg y)
def myDiv (x y : MyRat) : MyRat := myMul x (myInv y)
def myLe : MyRat → MyRat → Prop := Quotient.lift₂ preLe (fun _ _ _ _ ha hb => preLe_respects ha hb)
def myLt (x y : MyRat) : Prop := myLe x y ∧ ¬ myLe y x

instance : Zero MyRat := ⟨myZero⟩
instance : One MyRat := ⟨myOne⟩
instance : Add MyRat := ⟨myAdd⟩
instance : Neg MyRat := ⟨myNeg⟩
instance : Sub MyRat := ⟨mySub⟩
instance : Mul MyRat := ⟨myMul⟩
instance : Div MyRat := ⟨myDiv⟩
instance : LE MyRat := ⟨myLe⟩
instance : LT MyRat := ⟨myLt⟩

instance instOrderedFieldMyRat : OrderedField MyRat where
  inv := myInv
  add_assoc := by
    intro a b c
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound
    change preEq (preAdd (preAdd x y) z) (preAdd x (preAdd y z))
    dsimp [preEq]
    simp only [preAdd_num, preAdd_denI, Int.add_mul]
    ac_rfl
  add_comm := by
    intro a b
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply Quotient.sound
    change preEq (preAdd x y) (preAdd y x)
    dsimp [preEq]
    simp only [preAdd_num, preAdd_denI]
    ac_rfl
  zero_add := by
    intro a
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    change preEq (preAdd preZero x) x
    dsimp [preEq]
    rw [preAdd_num, preAdd_denI, preZero_num, preZero_denI, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg := by
    intro a
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    change preEq (preAdd (preNeg x) x) preZero
    dsimp [preEq]
    rw [preAdd_num, preAdd_denI, preNeg_num, preNeg_denI, preZero_num, preZero_denI,
        Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := by
    intro a b c
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound
    change preEq (preMul (preMul x y) z) (preMul x (preMul y z))
    dsimp [preEq]
    simp only [preMul_num, preMul_denI]
    ac_rfl
  mul_comm := by
    intro a b
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply Quotient.sound
    change preEq (preMul x y) (preMul y x)
    dsimp [preEq]
    simp only [preMul_num, preMul_denI]
    ac_rfl
  one_mul := by
    intro a
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    change preEq (preMul preOne x) x
    dsimp [preEq]
    rw [preMul_num, preMul_denI, preOne_num, preOne_denI, Int.one_mul, Int.one_mul]
  left_distrib := by
    intro a b c
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound
    change preEq (preMul x (preAdd y z)) (preAdd (preMul x y) (preMul x z))
    dsimp [preEq]
    simp only [preAdd_num, preAdd_denI, preMul_num, preMul_denI, Int.mul_add, Int.add_mul]
    have h1 : x.num * (y.num * z.denI) * (x.denI * y.denI * (x.denI * z.denI)) =
              x.num * y.num * (x.denI * z.denI) * (x.denI * (y.denI * z.denI)) := by ac_rfl
    have h2 : x.num * (z.num * y.denI) * (x.denI * y.denI * (x.denI * z.denI)) =
              x.num * z.num * (x.denI * y.denI) * (x.denI * (y.denI * z.denI)) := by ac_rfl
    rw [h1, h2]
  div_eq_mul_inv := fun _ _ => rfl
  mul_inv_cancel := by
    intro a ha
    induction a using Quotient.ind with | _ x =>
    have hnz : x.num ≠ 0 := by
      intro hz
      apply ha
      apply Quotient.sound
      change preEq x preZero
      dsimp [preEq]
      rw [preZero_num, preZero_denI, hz, Int.mul_one, Int.zero_mul]
    apply Quotient.sound
    change preEq (preMul x (preInv x)) preOne
    by_cases hpos : 0 < x.num
    · rw [preInv_pos x hpos]
      dsimp [preEq]
      rw [preMul_num, preMul_denI, preOne_num, preOne_denI, Int.mul_one, Int.one_mul]
      dsimp [PreRat.denI]
      have hto : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (Int.le_of_lt hpos)
      rw [hto]; exact Int.mul_comm _ _
    · have hneg : x.num < 0 := by omega
      rw [preInv_neg x hneg]
      dsimp [preEq]
      rw [preMul_num, preMul_denI, preOne_num, preOne_denI, Int.mul_one, Int.one_mul]
      dsimp [PreRat.denI]
      have hto : ((-x.num).toNat : Int) = -x.num := Int.toNat_of_nonneg (by omega)
      rw [hto, Int.mul_neg, ← Int.neg_mul]; exact Int.mul_comm _ _
  zero_ne_one := by
    intro h
    have h1 : preEq preZero preOne := Quotient.exact h
    dsimp [preEq, preZero, preOne, PreRat.denI] at h1
    omega
  le_refl := by
    intro a
    induction a using Quotient.ind with | _ x =>
    change preLe x x
    exact Int.le_refl _
  le_trans := by
    intro a b c hab hbc
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    change preLe x y at hab
    change preLe y z at hbc
    change preLe x z
    dsimp [preLe] at hab hbc ⊢
    have h1 := Int.mul_le_mul_of_nonneg_right hab z.denI_nonneg
    have h2 := Int.mul_le_mul_of_nonneg_right hbc x.denI_nonneg
    have hsw1 : x.num * y.denI * z.denI = x.num * z.denI * y.denI := by ac_rfl
    have hsw2 : y.num * x.denI * z.denI = y.num * z.denI * x.denI := by ac_rfl
    have hsw3 : z.num * y.denI * x.denI = z.num * x.denI * y.denI := by ac_rfl
    rw [hsw1, hsw2] at h1
    rw [hsw3] at h2
    exact Int.le_of_mul_le_mul_right (Int.le_trans h1 h2) y.denI_pos
  le_antisymm := by
    intro a b hab hba
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply Quotient.sound
    change preEq x y
    change preLe x y at hab
    change preLe y x at hba
    exact Int.le_antisymm hab hba
  le_total := by
    intro a b
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    change preLe x y ∨ preLe y x
    exact Int.le_total _ _
  add_le_add_left := by
    intro a b c hab
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    change preLe x y at hab
    change preLe (preAdd z x) (preAdd z y)
    dsimp [preLe] at hab ⊢
    rw [preAdd_num, preAdd_denI, preAdd_num, preAdd_denI, Int.add_mul, Int.add_mul]
    have hdz_nn : 0 ≤ z.denI * z.denI := Int.mul_nonneg z.denI_nonneg z.denI_nonneg
    have hm := Int.mul_le_mul_of_nonneg_right hab hdz_nn
    have hsw1 : x.num * y.denI * (z.denI * z.denI) = x.num * z.denI * (z.denI * y.denI) := by ac_rfl
    have hsw2 : y.num * x.denI * (z.denI * z.denI) = y.num * z.denI * (z.denI * x.denI) := by ac_rfl
    rw [hsw1, hsw2] at hm
    have h1 : z.num * x.denI * (z.denI * y.denI) = z.num * y.denI * (z.denI * x.denI) := by ac_rfl
    rw [h1]
    exact Int.add_le_add_left hm _
  mul_nonneg := by
    intro a b ha hb
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    change preLe preZero x at ha
    change preLe preZero y at hb
    change preLe preZero (preMul x y)
    dsimp [preLe] at ha hb ⊢
    rw [preZero_num, preZero_denI, Int.zero_mul, Int.mul_one] at ha hb
    rw [preZero_num, preZero_denI, preMul_num, Int.zero_mul, Int.mul_one]
    exact Int.mul_nonneg ha hb
  lt_iff_le_not_le := fun _ _ => Iff.rfl

end ConcreteInstance

-- ============================================================
-- Axiom Verification (Standard Lean 4 Core Axioms Only)
-- ============================================================

#print axioms Cx.parallelogram
#print axioms Cx.rev_triangle_sq
#print axioms matPow_shift_diag
#print axioms power_iter_upper
#print axioms power_iter_lower
#print axioms row_norm_lower
#print axioms step1_radius_bounds
#print axioms gapfree_largest_eigenvalue
#print axioms RightmostTheorem.rightmost_real_part_bound
#print axioms RightmostTheorem.rightmost_quadratic_separation
#print axioms ConcreteInstance.instOrderedFieldMyRat





