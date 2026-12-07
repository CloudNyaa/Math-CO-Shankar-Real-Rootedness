import ShankarCoefficients
import ShankarBallotEnds

/-!
# Generating-series extraction for the ballot convolution

Use the formal variable z in PowerSeries (Polynomial ℝ), and x in the
coefficient ring. With y=z/(1-z), prove the coefficient of
(1+xy)^(k-1)(1-xy²) equals the ballot endpoint count, and that the
cumulative self-convolution is exactly the manuscript's explicitB.

The correspondence between original words and pairs of ballot words with
the requisite endpoint statistics is established by ShankarHalves and
ShankarRunCoordinates and completed in ShankarBridge.
-/

noncomputable section
namespace ShankarConvolution
open ShankarCoefficients
abbrev R := Polynomial ℝ
abbrev S := PowerSeries R

def G : S := PowerSeries.mk 1
def Y : S := PowerSeries.X * G
def x : S := PowerSeries.C R Polynomial.X

def T : ℕ → ℕ → ℕ
  | 0,r => if r=0 then 1 else 0
  | _+1,0 => 0
  | j+1,r+1 => r.choose j

theorem coeff_Y_pow (j r : ℕ) :
    PowerSeries.coeff R r (Y^j) = (T j r : R) := by
  cases j with
  | zero => simp [T, PowerSeries.coeff_one, apply_ite]
  | succ j =>
    unfold Y G
    rw [mul_pow, PowerSeries.coeff_X_pow_mul', PowerSeries.mk_one_pow_eq_mk_choose_add R j]
    cases r with
    | zero => simp [T]
    | succ r =>
      by_cases h : j+1 ≤ r+1
      · rw [if_pos h, PowerSeries.coeff_mk]
        have he : j + (r+1-(j+1)) = r := by omega
        rw [he]
        rfl
      · rw [if_neg h]
        simp [T, Nat.choose_eq_zero_of_lt (show r<j by omega)]

theorem coeff_Y_pow_G (j r : ℕ) :
    PowerSeries.coeff R r (Y^j*G) = (r.choose j : R) := by
  unfold Y
  rw [mul_pow, mul_assoc, ← pow_succ]
  unfold G
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add R j, PowerSeries.coeff_X_pow_mul']
  by_cases h : j ≤ r
  · rw [if_pos h, PowerSeries.coeff_mk, show j+(r-j)=r by omega]
  · simp [h, Nat.choose_eq_zero_of_lt (by omega : r<j)]

theorem expand_power (m : ℕ) :
    (1+x*Y)^m =
      ∑ i ∈ Finset.range (m+1),
        PowerSeries.C R (Polynomial.C (m.choose i:ℝ)*Polynomial.X^i)*Y^i := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  unfold x
  rw [map_mul, map_pow, Polynomial.C_eq_natCast, map_natCast]
  ring

theorem shifted_coeff (m l r d : ℕ) (z : S) (g : ℕ → ℕ)
    (hg : ∀ j, PowerSeries.coeff R r (Y^j*z) = (g j:R)) :
    (PowerSeries.coeff R r ((1+x*Y)^m*(x^l*Y^(2*l))*z)).coeff d =
      if l ≤ d then (m.choose (d-l):ℝ)*(g (d+l):ℝ) else 0 := by
  rw [expand_power, Finset.sum_mul, Finset.sum_mul, map_sum, Polynomial.finset_sum_coeff]
  have hterm (i : ℕ) :
      (PowerSeries.coeff R r
        (PowerSeries.C R (Polynomial.C (m.choose i:ℝ)*Polynomial.X^i)*Y^i*
          (x^l*Y^(2*l))*z)).coeff d =
        if d=i+l then (m.choose i:ℝ)*(g (i+2*l):ℝ) else 0 := by
    have he :
        PowerSeries.C R (Polynomial.C (m.choose i:ℝ)*Polynomial.X^i)*Y^i*
          (x^l*Y^(2*l))*z =
        PowerSeries.C R (Polynomial.C (m.choose i:ℝ)*Polynomial.X^(i+l))*
          (Y^(i+2*l)*z) := by
      unfold x
      simp only [pow_add, map_mul, map_pow]
      ring
    rw [he, PowerSeries.coeff_C_mul, hg]
    rw [← Polynomial.C_eq_natCast]
    have hh : Polynomial.C (m.choose i:ℝ)*Polynomial.X^(i+l)*
        Polynomial.C (g (i+2*l):ℝ) =
        Polynomial.C ((m.choose i:ℝ)*(g (i+2*l):ℝ))*Polynomial.X^(i+l) := by
      rw [map_mul]
      ring
    rw [hh, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  by_cases hl : l ≤ d
  · rw [if_pos hl]
    by_cases hm : d-l ≤ m
    · rw [Finset.sum_eq_single_of_mem (d-l) (Finset.mem_range.mpr (by omega))]
      · rw [if_pos (by omega : d=d-l+l), show d-l+2*l=d+l by omega]
      · intro i _ hi
        exact if_neg (by omega)
    · have hz : m.choose (d-l) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hz, Nat.cast_zero, zero_mul]
      apply Finset.sum_eq_zero
      intro i hi
      have hlt := Finset.mem_range.mp hi
      exact if_neg (by omega)
  · rw [if_neg hl]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (by omega)

def A (m : ℕ) : S := (1+x*Y)^m*(1-x*Y^2)

def P (k r : ℕ) : R := PowerSeries.coeff R r (A (k-1))

theorem P_coeff (k r d : ℕ) :
    (P k r).coeff d =
      chooseR (k-1) d * (T d r:ℝ) -
        prevChoose (k-1) d * (T (d+1) r:ℝ) := by
  have h (j : ℕ) : PowerSeries.coeff R r (Y^j*(1:S)) = (T j r:R) := by
    rw [mul_one, coeff_Y_pow]
  have h0 := shifted_coeff (k-1) 0 r d 1 (fun j => T j r) h
  have h1 := shifted_coeff (k-1) 1 r d 1 (fun j => T j r) h
  simp only [pow_zero, mul_zero, one_mul, mul_one, zero_le, if_true, Nat.sub_zero,
    Nat.add_zero] at h0
  simp only [pow_one, Nat.mul_one, mul_one] at h1
  unfold P A
  rw [mul_sub, mul_one, map_sub, Polynomial.coeff_sub,h0,h1]
  cases d with
  | zero => simp [prevChoose,chooseR]
  | succ d => simp [prevChoose,chooseR]

theorem P_endpoint_count (k r d : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    (P k r).coeff (d+1) =
      ((ShankarBallotEnds.endpointPairs (k-1) (r-1) d).card : ℝ) := by
  have hn : r-1 ≤ k-1 := Nat.sub_le_sub_right hrk 1
  have h := ShankarBallotEnds.endpointPairs_card (k-1) (r-1) d hn
  have he : ((ShankarBallotEnds.endpointPairs (k-1) (r-1) d).card : ℝ) +
      ((k-1).choose d:ℝ)*((r-1).choose (d+1):ℝ) =
      ((k-1).choose (d+1):ℝ)*((r-1).choose d:ℝ) := by
    exact_mod_cast h
  rw [P_coeff]
  obtain ⟨r',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  simp only [prevChoose,chooseR,T,Nat.succ_eq_add_one,Nat.add_sub_cancel_right] at he ⊢
  linear_combination -he

theorem P_zero_r (k : ℕ) : P k 0 = 1 := by
  ext d
  rw [P_coeff]
  cases d with
  | zero => simp [T,chooseR,prevChoose,Polynomial.coeff_one]
  | succ d => simp [T,prevChoose,Polynomial.coeff_one]

theorem P_const_nonzero_r (k r : ℕ) (hr : r ≠ 0) : (P k r).coeff 0 = 0 := by
  rw [P_coeff]
  simp [T,hr,prevChoose]

def convolution (k : ℕ) : R :=
  ∑ j ∈ Finset.range (k+1), ∑ ij ∈ Finset.antidiagonal j, P k ij.1 * P k ij.2

theorem convolution_series (k : ℕ) :
    convolution k = PowerSeries.coeff R k ((A (k-1))^2*G) := by
  unfold convolution
  symm
  rw [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun p : ℕ × ℕ => PowerSeries.coeff R p.1 ((A (k-1))^2) *
      PowerSeries.coeff R p.2 G) k]
  simp only [G,PowerSeries.coeff_mk,Pi.one_apply,mul_one,pow_two,PowerSeries.coeff_mul,P]

theorem cumulative_explicit (k : ℕ) :
    PowerSeries.coeff R k ((A (k-1))^2*G) = explicitB k := by
  let m := 2*k-2
  have hm : (k-1)+(k-1)=m := by dsimp [m]; omega
  let Q : S := (1+x*Y)^m
  have he : (A (k-1))^2*G =
      Q*(x^0*Y^(2*0))*G -
        2*(Q*(x^1*Y^(2*1))*G) +
        Q*(x^2*Y^(2*2))*G := by
    unfold A
    rw [mul_pow, pow_two ((1+x*Y)^(k-1)), ← pow_add, hm]
    dsimp [Q]
    ring
  have hh (j : ℕ) : PowerSeries.coeff R k (Y^j*G) = (k.choose j:R) :=
    coeff_Y_pow_G j k
  have h0 := shifted_coeff m 0 k
  have h1 := shifted_coeff m 1 k
  have h2 := shifted_coeff m 2 k
  ext d
  rw [he, map_add, map_sub]
  have ht : PowerSeries.coeff R k (2*(Q*(x^1*Y^(2*1))*G)) =
      2*PowerSeries.coeff R k (Q*(x^1*Y^(2*1))*G) := by
    have hc : (2:S) = PowerSeries.C R 2 := (map_natCast (PowerSeries.C R) 2).symm
    rw [hc,PowerSeries.coeff_C_mul]
  rw [ht,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_ofNat_mul]
  change (PowerSeries.coeff R k ((1+x*Y)^m*(x^0*Y^(2*0))*G)).coeff d -
    2*(PowerSeries.coeff R k ((1+x*Y)^m*(x^1*Y^(2*1))*G)).coeff d +
      (PowerSeries.coeff R k ((1+x*Y)^m*(x^2*Y^(2*2))*G)).coeff d =
        (explicitB k).coeff d
  rw [h0 d G _ hh,h1 d G _ hh,h2 d G _ hh,explicitB_coeff]
  by_cases hd : d ≤ k
  · rw [if_pos hd]
    unfold bcoef
    cases d with
    | zero => simp [m,chooseR,prevChoose,prev2Choose]
    | succ d =>
      cases d with
      | zero => simp [m,chooseR,prevChoose,prev2Choose]
      | succ d => simp [m,chooseR,prevChoose,prev2Choose, Nat.add_assoc, mul_assoc]
  · rw [if_neg hd]
    have h0z : k.choose (d+0)=0 := Nat.choose_eq_zero_of_lt (by omega)
    have h1z : k.choose (d+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2z : k.choose (d+2)=0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0z,h1z,h2z]
    simp

theorem convolution_eq_explicit (k : ℕ) : convolution k = explicitB k :=
  (convolution_series k).trans (cumulative_explicit k)

#print axioms ShankarConvolution.P_endpoint_count
#print axioms ShankarConvolution.convolution_eq_explicit

end ShankarConvolution
