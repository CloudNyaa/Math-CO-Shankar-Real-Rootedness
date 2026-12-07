import ShankarRoots

/-!
# The manuscript's explicit polynomial and its differential identities

The explicit coefficient polynomial is deliberately not substituted for
Shankar.sourcePolynomial. The all-k combinatorial coefficient identity connecting these objects is
proved in ShankarBridge; ShankarAudit exports the paper-level formula.
-/
noncomputable section
namespace ShankarCoefficients
open Polynomial

def chooseR (n d : ℕ) : ℝ := n.choose d

def prevChoose (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | d+1 => chooseR n d

def prev2Choose (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | d+2 => chooseR n d

theorem choose_drop_same (n d : ℕ) :
    ((n:ℝ)+1)*chooseR n d = ((n:ℝ)+1-d)*chooseR (n+1) d := by
  by_cases hd : d ≤ n+1
  · have h : (n.choose d : ℝ) * ((n+1:ℕ):ℝ) =
        ((n+1).choose d : ℝ) * ((n+1-d:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n d
    rw [Nat.cast_sub hd] at h
    push_cast at h
    unfold chooseR
    linear_combination h
  · simp [chooseR, Nat.choose_eq_zero_of_lt (show n<d by omega),
      Nat.choose_eq_zero_of_lt (show n+1<d by omega)]

theorem choose_drop_left (n d : ℕ) :
    ((n:ℝ)+1)*chooseR n d = ((d:ℝ)+1)*chooseR (n+1) (d+1) := by
  have h : ((n+1:ℕ):ℝ) * (n.choose d : ℝ) =
      ((n+1).choose (d+1) : ℝ) * ((d+1:ℕ):ℝ) := by
    exact_mod_cast Nat.succ_mul_choose_eq n d
  push_cast at h
  unfold chooseR
  linear_combination h

theorem choose_succ_R (n d : ℕ) :
    ((d:ℝ)+1)*chooseR n (d+1) = ((n:ℝ)-d)*chooseR n d := by
  by_cases hd : d ≤ n
  · have h : (n.choose (d+1) : ℝ) * ((d+1:ℕ):ℝ) =
        (n.choose d : ℝ) * ((n-d:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n d
    rw [Nat.cast_sub hd] at h
    push_cast at h
    unfold chooseR
    linear_combination h
  · simp [chooseR, Nat.choose_eq_zero_of_lt (show n<d by omega),
      Nat.choose_eq_zero_of_lt (show n<d+1 by omega)]

theorem drop2_same (n d : ℕ) :
    ((n:ℝ)+2)*((n:ℝ)+1)*chooseR n d =
      ((n:ℝ)+2-d)*((n:ℝ)+1-d)*chooseR (n+2) d := by
  have h1 := choose_drop_same n d
  have h2 := choose_drop_same (n+1) d
  push_cast at h2
  linear_combination ((n:ℝ)+2)*h1 + ((n:ℝ)+1-d)*h2

theorem drop2_one (n d : ℕ) :
    ((n:ℝ)+2)*((n:ℝ)+1)*prevChoose n d =
      (d:ℝ)*((n:ℝ)+2-d)*chooseR (n+2) d := by
  cases d with
  | zero => simp [prevChoose]
  | succ d =>
    simp only [prevChoose, Nat.cast_succ]
    have h1 := choose_drop_left n d
    have h2 := choose_drop_same (n+1) (d+1)
    push_cast at h2
    linear_combination ((n:ℝ)+2)*h1 + ((d:ℝ)+1)*h2

theorem drop2_two (n d : ℕ) :
    ((n:ℝ)+2)*((n:ℝ)+1)*prev2Choose n d =
      (d:ℝ)*((d:ℝ)-1)*chooseR (n+2) d := by
  cases d with
  | zero => simp [prev2Choose]
  | succ d =>
    cases d with
    | zero => simp [prev2Choose]
    | succ d =>
      simp only [prev2Choose, Nat.cast_succ]
      have h1 := choose_drop_left n d
      have h2 := choose_drop_left (n+1) (d+1)
      push_cast at h2
      linear_combination ((n:ℝ)+2)*h1 + ((d:ℝ)+1)*h2

def hcoef (k d : ℕ) : ℝ := chooseR (2*k) d * chooseR (k+2) (d+2)

def bcoef (k d : ℕ) : ℝ :=
  chooseR (2*k-2) d * chooseR k d -
    2 * prevChoose (2*k-2) d * chooseR k (d+1) +
    prev2Choose (2*k-2) d * chooseR k (d+2)

def denom (k : ℕ) : ℝ :=
  (2*(k:ℝ))*(2*(k:ℝ)-1)*((k:ℝ)+1)*((k:ℝ)+2)

theorem coefficient_relation (k d : ℕ) (hk : 2 ≤ k) :
    denom k * bcoef k d =
      (((k:ℝ)^2-k+4)*(d:ℝ)^2 + (3*(k:ℝ)^2-13*k+2)*d +
        (8*(k:ℝ)^2-4*k))*hcoef k d := by
  have hm : 2*k-2+2=2*k := by omega
  have hmR : ((2*k-2:ℕ):ℝ) = 2*(k:ℝ)-2 := by
    have hz : ((2*k-2:ℕ):ℝ)+2 = ((2*k:ℕ):ℝ) := by exact_mod_cast hm
    push_cast at hz
    linarith
  let K : ℝ := k
  let j : ℝ := d
  let A := (2*K)*(2*K-1)
  let E := (K+2)*(K+1)
  have ha0 : A*chooseR (2*k-2) d =
      (2*K-j)*(2*K-j-1)*chooseR (2*k) d := by
    have h := drop2_same (2*k-2) d
    rw [hmR,hm] at h
    dsimp [A,K,j]
    linear_combination h
  have ha1 : A*prevChoose (2*k-2) d =
      j*(2*K-j)*chooseR (2*k) d := by
    have h := drop2_one (2*k-2) d
    rw [hmR,hm] at h
    dsimp [A,K,j]
    linear_combination h
  have ha2 : A*prev2Choose (2*k-2) d =
      j*(j-1)*chooseR (2*k) d := by
    have h := drop2_two (2*k-2) d
    rw [hmR,hm] at h
    dsimp [A,K,j]
    linear_combination h
  have hb0 : E*chooseR k d =
      (j+2)*(j+1)*chooseR (k+2) (d+2) := by
    have h := drop2_two k (d+2)
    simp only [prev2Choose, Nat.cast_add, Nat.cast_ofNat] at h
    dsimp [E,K,j]
    linear_combination h
  have hb1 : E*chooseR k (d+1) =
      (j+2)*(K-j)*chooseR (k+2) (d+2) := by
    have h := drop2_one k (d+2)
    simp only [prevChoose, Nat.cast_add, Nat.cast_ofNat] at h
    dsimp [E,K,j]
    linear_combination h
  have hb2 : E*chooseR k (d+2) =
      (K-j)*(K-j-1)*chooseR (k+2) (d+2) := by
    have h := drop2_same k (d+2)
    push_cast at h
    dsimp [E,K,j]
    linear_combination h
  calc
    denom k * bcoef k d =
      (A*chooseR (2*k-2) d)*(E*chooseR k d) -
      2*(A*prevChoose (2*k-2) d)*(E*chooseR k (d+1)) +
      (A*prev2Choose (2*k-2) d)*(E*chooseR k (d+2)) := by
        unfold denom bcoef A E K
        ring
    _ = ((2*K-j)*(2*K-j-1)*(j+2)*(j+1) -
        2*j*(2*K-j)*(j+2)*(K-j) +
        j*(j-1)*(K-j)*(K-j-1))*hcoef k d := by
          rw [ha0,hb0,ha1,hb1,ha2,hb2]
          unfold hcoef
          ring
    _ = _ := by
      rw [ShankarRoots.coefficient_numerator]

def explicitB (k : ℕ) : ℝ[X] :=
  ∑ d ∈ Finset.range (k+1), C (bcoef k d) * X^d

theorem finite_coefficient (f : ℕ → ℝ) (k d : ℕ) :
    (∑ i ∈ Finset.range (k+1), C (f i) * X^i : ℝ[X]).coeff d =
      if d ≤ k then f d else 0 := by
  rw [Polynomial.finset_sum_coeff]
  by_cases hd : d ≤ k
  · rw [if_pos hd, Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro i _ hi
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hi]
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro i hi
    have hn : d ≠ i := by
      have := Finset.mem_range.mp hi
      omega
    simp [Polynomial.coeff_C_mul_X_pow, hn]

theorem explicitB_coeff (k d : ℕ) :
    (explicitB k).coeff d = if d ≤ k then bcoef k d else 0 := by
  exact finite_coefficient (bcoef k) k d

theorem auxH_coeff (k d : ℕ) :
    (ShankarRoots.auxH k).coeff d = hcoef k d := by
  change (∑ i ∈ Finset.range (k+1), C (hcoef k i) * X^i : ℝ[X]).coeff d = hcoef k d
  rw [finite_coefficient]
  by_cases hd : d ≤ k
  · rw [if_pos hd]
  · rw [if_neg hd]
    simp [hcoef, chooseR, Nat.choose_eq_zero_of_lt (show k+2<d+2 by omega)]

def theta (p : ℝ[X]) : ℝ[X] := X*p.derivative

theorem theta_coeff (p : ℝ[X]) (d : ℕ) :
    (theta p).coeff d = (d:ℝ)*p.coeff d := by
  cases d with
  | zero => simp [theta]
  | succ d =>
    rw [theta, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

theorem coefficient_differential (k : ℕ) (hk : 2 ≤ k) :
    C (denom k) * explicitB k =
      C ((k:ℝ)^2-k+4) * theta (theta (ShankarRoots.auxH k)) +
      C (3*(k:ℝ)^2-13*k+2) * theta (ShankarRoots.auxH k) +
      C (8*(k:ℝ)^2-4*k) * ShankarRoots.auxH k := by
  ext d
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, theta_coeff, explicitB_coeff, auxH_coeff]
  by_cases hd : d ≤ k
  · rw [if_pos hd]
    linear_combination coefficient_relation k d hk
  · rw [if_neg hd]
    have hz : hcoef k d = 0 := by
      simp [hcoef, chooseR, Nat.choose_eq_zero_of_lt (show k+2<d+2 by omega)]
    simp [hz]

theorem hcoef_recurrence (k d : ℕ) :
    ((d:ℝ)+1)*((d:ℝ)+3)*hcoef k (d+1) =
      (2*(k:ℝ)-d)*((k:ℝ)-d)*hcoef k d := by
  have h1 := choose_succ_R (2*k) d
  have h2 := choose_succ_R (k+2) (d+2)
  push_cast at h1 h2
  calc
    _ = (((d:ℝ)+1)*chooseR (2*k) (d+1)) *
        (((d:ℝ)+3)*chooseR (k+2) (d+3)) := by
          unfold hcoef
          ring
    _ = (((2*k:ℕ):ℝ)-d)*chooseR (2*k) d *
        (((k+2:ℕ):ℝ)-((d+2:ℕ):ℝ))*chooseR (k+2) (d+2) := by
          push_cast
          rw [h1]
          have he : ((d:ℝ)+3)*chooseR (k+2) (d+3) =
              ((k:ℝ)+2-((d:ℝ)+2))*chooseR (k+2) (d+2) := by
            linear_combination h2
          rw [he]
          ring
    _ = _ := by unfold hcoef; push_cast; ring

theorem auxiliary_differential (k : ℕ) :
    theta (theta (ShankarRoots.auxH k)) + C 2 * theta (ShankarRoots.auxH k) =
      X * (theta (theta (ShankarRoots.auxH k)) -
        C (3*(k:ℝ))*theta (ShankarRoots.auxH k) +
        C (2*(k:ℝ)^2)*ShankarRoots.auxH k) := by
  ext d
  cases d with
  | zero => simp [theta_coeff]
  | succ d =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, theta_coeff, auxH_coeff, Nat.cast_succ]
    linear_combination hcoef_recurrence k d

theorem explicitB_at_aux_root (k : ℕ) (hk : 2 ≤ k) (r : ℝ)
    (hr : (ShankarRoots.auxH k).eval r = 0) :
    denom k*(1-r)*(explicitB k).eval r =
      ShankarRoots.L k r * r * (ShankarRoots.auxH k).derivative.eval r := by
  let H := ShankarRoots.auxH k
  let t := (theta (theta H)).eval r
  let u := (theta H).eval r
  let v := H.eval r
  have he1 : denom k*(explicitB k).eval r =
      ((k:ℝ)^2-k+4)*t + (3*(k:ℝ)^2-13*k+2)*u +
        (8*(k:ℝ)^2-4*k)*v := by
    have h := congrArg (fun p : ℝ[X] => p.eval r) (coefficient_differential k hk)
    simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C] using h
  have he2 : t+2*u = r*(t-3*(k:ℝ)*u+2*(k:ℝ)^2*v) := by
    have h := congrArg (fun p : ℝ[X] => p.eval r) (auxiliary_differential k)
    simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X] using h
  have h := ShankarRoots.differential_elimination (k:ℝ) r t u v he2
  rw [← he1, show v=0 from hr, mul_zero, zero_add] at h
  have hu : u = r*(ShankarRoots.auxH k).derivative.eval r := by
    simp [u, H, theta]
  rw [hu] at h
  linear_combination h

#print axioms ShankarCoefficients.coefficient_relation
#print axioms ShankarCoefficients.coefficient_differential
#print axioms ShankarCoefficients.auxiliary_differential
#print axioms ShankarCoefficients.explicitB_at_aux_root

end ShankarCoefficients
