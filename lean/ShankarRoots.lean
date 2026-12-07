import Mathlib

/-!
# Algebra and root-count argument

The polynomial arithmetic and real-analysis lemmas below isolate the
all-parameter inequalities and the last sign-alternation step of the
manuscript. They do not assume the original conjecture. The auxiliary polynomial and sign arguments are completed here and in
ShankarAnalytic. ShankarBridge connects the coefficient formula to the
source word definition, and ShankarAudit checks the literal paper statement.
-/

noncomputable section
namespace ShankarRoots
open Polynomial

def L (k x : ℝ) : ℝ := k^2 - 11*k - 6 - (3*k^3-k+2)*x

def moment (k : ℝ) : ℝ := k^2*(2*k^2+9*k-3)/18

theorem coefficient_numerator (k d : ℝ) :
    (2*k-d)*(2*k-d-1)*(d+2)*(d+1)
      - 2*d*(2*k-d)*(d+2)*(k-d)
      + d*(d-1)*(k-d)*(k-d-1)
      = (k^2-k+4)*d^2 + (3*k^2-13*k+2)*d + (8*k^2-4*k) := by
  ring

-- Substitute the hypergeometric recurrence for theta^2 H.
theorem differential_elimination (k x t u v : ℝ)
    (h : t+2*u = x*(t-3*k*u+2*k^2*v)) :
    (1-x)*((k^2-k+4)*t+(3*k^2-13*k+2)*u+(8*k^2-4*k)*v) =
      ((8*k^2-4*k)+(2*(k^2-k+4)*k^2-(8*k^2-4*k))*x)*v + L k x*u := by
  unfold L
  linear_combination (k^2-k+4) * h

theorem moment_upper (k : ℝ) (hk : 6 ≤ k) :
    moment k < 16*k^4/81 := by
  have hk0 : 0 ≤ k := by linarith
  have hprod : 0 ≤ k*(k-6) := mul_nonneg hk0 (sub_nonneg.mpr hk)
  have h : 2*(2*k^2+9*k-3) ≤ 7*k^2 := by nlinarith only [hprod]
  calc
    moment k ≤ 7*k^4/36 := by
      unfold moment
      have hh := mul_le_mul_of_nonneg_left h (sq_nonneg k)
      nlinarith only [hh]
    _ < 16*k^4/81 := by
      have hp : 0 < k^4 := pow_pos (by linarith) _
      linarith

theorem root_distance (k r : ℝ) (hk : 6 ≤ k) (hr : r < 0)
    (hm : 1/r^2 ≤ moment k) : r < -9/(4*k^2) := by
  have hk0 : 0 < k := by linarith
  have hrne : r ≠ 0 := ne_of_lt hr
  have hr2 : 0 < r^2 := by positivity
  have hk4 : 0 < 4*k^2 := by positivity
  have hm' : 1/r^2 < 16*k^4/81 := lt_of_le_of_lt hm (moment_upper k hk)
  have hmul := (div_lt_iff₀ hr2).mp hm'
  by_contra! h
  have hh := (div_le_iff₀ hk4).mp h
  have h0 : 0 ≤ 9+4*k^2*r := by nlinarith only [hh]
  have h1 : 0 ≤ 9-4*k^2*r := by linarith [mul_neg_of_pos_of_neg hk4 hr]
  have hprod := mul_nonneg h0 h1
  nlinarith only [hprod, hmul]

theorem L_positive (k r : ℝ) (hk : 6 ≤ k)
    (hroot : r < -9/(4*k^2)) : 0 < L k r := by
  have hk0 : 0 < k := by linarith
  have hk4 : 0 < 4*k^2 := by positivity
  have hk2 : 0 ≤ k^2-36 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k+6 by linarith)]
  have hk3 : 0 ≤ k*(k^2-36) := mul_nonneg hk0.le hk2
  have ha : 0 < 3*k^3-k+2 := by nlinarith only [hk3, hk]
  have hpos : 0 < 3*k^3-9*k+18 := by nlinarith only [hk3, hk]
  have hb : -6*k ≤ k^2-11*k-6 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k+1 by linarith)]
  have hbound : r*(4*k^2) < -9 := (lt_div_iff₀ hk4).mp hroot
  have h1 := mul_le_mul_of_nonneg_left hb hk4.le
  have h2 := mul_lt_mul_of_pos_left hbound ha
  have hp : 0 < (4*k^2)*L k r := by
    unfold L
    nlinarith only [h1, h2, hpos]
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hk4.le hn)) hp

theorem opposite_signs (A C u v : ℝ) (hA : 0 < A) (hC : C < 0)
    (he : A*u = C*v) : (0 < u ↔ v < 0) ∧ (u < 0 ↔ 0 < v) := by
  constructor
  · constructor
    · intro hu
      by_contra! hv
      linarith only [he, mul_pos hA hu, mul_nonpos_of_nonpos_of_nonneg hC.le hv]
    · intro hv
      by_contra! hu
      linarith only [he, mul_pos_of_neg_of_neg hC hv, mul_nonpos_of_nonneg_of_nonpos hA.le hu]
  · constructor
    · intro hu
      by_contra! hv
      linarith only [he, mul_neg_of_pos_of_neg hA hu, mul_nonneg_of_nonpos_of_nonpos hC.le hv]
    · intro hv
      by_contra! hu
      linarith only [he, mul_neg_of_neg_of_pos hC hv, mul_nonneg hA.le hu]

-- At a negative auxiliary root, the manuscript's identity reverses signs.
theorem root_sign_transfer (k r D b hprime : ℝ) (hk : 6 ≤ k) (hr : r < 0)
    (hm : 1/r^2 ≤ moment k) (hD : 0 < D)
    (he : (D*(1-r))*b = (L k r*r)*hprime) :
    (0 < b ↔ hprime < 0) ∧ (b < 0 ↔ 0 < hprime) := by
  have hL := L_positive k r hk (root_distance k r hk hr hm)
  exact opposite_signs _ _ _ _ (mul_pos hD (by linarith))
    (mul_neg_of_pos_of_neg hL hr) he

-- IVT with strict endpoints: a nonzero sign change forces an interior zero.
theorem zero_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hs : f a * f b < 0) :
    ∃ r, a < r ∧ r < b ∧ f r = 0 := by
  rcases mul_neg_iff.mp hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hz : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hb.le, ha.le⟩
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hab.le hf.continuousOn hz
    refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, he⟩
    · intro h
      rw [← h] at he
      exact (ne_of_gt ha) he
    · intro h
      rw [h] at he
      exact (ne_of_lt hb) he
  · have hz : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha.le, hb.le⟩
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc hab.le hf.continuousOn hz
    refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, he⟩
    · intro h
      rw [← h] at he
      exact (ne_of_lt ha) he
    · intro h
      rw [h] at he
      exact (ne_of_gt hb) he

-- A degree bound and n disjoint sign-changing intervals suffice for n
-- distinct negative roots. This applies to arbitrary n, not a finite test.
theorem alternating_root_count_exact (p : ℝ[X]) (n : ℕ)
    (x : Fin (n+1) → ℝ) (hp : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (hmono : StrictMono x) (hneg : ∀ i, x i ≤ 0)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    p.natDegree = n ∧ p.roots.card = n ∧ p.roots.Nodup ∧ ∀ r ∈ p.roots, r < 0 := by
  classical
  have hroot : ∀ i : Fin n, ∃ r : ℝ,
      x i.castSucc < r ∧ r < x i.succ ∧ p.eval r = 0 := by
    intro i
    exact zero_between p.continuous (hmono (Fin.castSucc_lt_succ i)) (hsign i)
  choose r hlo hhi hzero using hroot
  have hinj : Function.Injective r := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · have ht : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        change i.val < j.val at hij
        omega
      have hm := hmono.monotone ht
      linarith [hhi i, hlo j]
    · have ht : j.succ ≤ i.castSucc := by
        change j.val + 1 ≤ i.val
        change j.val < i.val at hji
        omega
      have hm := hmono.monotone ht
      linarith [hhi j, hlo i]
  let s : Finset ℝ := Finset.univ.image r
  have hc : s.card = n := by
    change (Finset.univ.image r).card = n
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hsub : s.val ⊆ p.roots := by
    intro y hy
    have hy' : y ∈ Finset.univ.image r := hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy'
    exact (Polynomial.mem_roots hp).2 (hzero i)
  have hle : s.val ≤ p.roots := Finset.val_le_iff_val_subset.2 hsub
  have hlow : s.card ≤ p.roots.card := Multiset.card_le_card hle
  have hupper := Polynomial.card_roots' p
  have hs : p.roots.card ≤ s.val.card := by
    change p.roots.card ≤ s.card
    omega
  have hall : s.val = p.roots := Multiset.eq_of_le_of_card_le hle hs
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [← hall]
    exact s.nodup
  · intro y hy
    rw [← hall] at hy
    have hy' : y ∈ Finset.univ.image r := hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy'
    exact lt_of_lt_of_le (hhi i) (hneg i.succ)

theorem alternating_root_count (p : ℝ[X]) (n : ℕ)
    (x : Fin (n+1) → ℝ) (hp : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (hmono : StrictMono x) (hneg : ∀ i, x i ≤ 0)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    p.roots.card = p.natDegree ∧ p.roots.Nodup ∧ ∀ r ∈ p.roots, r < 0 := by
  obtain ⟨hd,hc,hn,hr⟩ := alternating_root_count_exact p n x hp hdegree hmono hneg hsign
  exact ⟨hc.trans hd.symm,hn,hr⟩

theorem all_complex_roots_real (p : ℝ[X]) (hp : p ≠ 0)
    (hc : p.roots.card = p.natDegree) :
    ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → z.im = 0 := by
  intro z hz
  have hmap : p.map Complex.ofRealHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have hm : z ∈ (p.map Complex.ofRealHom).roots := (Polynomial.mem_roots hmap).mpr hz
  rw [← Polynomial.roots_map_of_injective_of_card_eq_natDegree Complex.ofReal_injective hc] at hm
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hm
  exact Complex.ofReal_im a

theorem real_rooted_of_alternation (p : ℝ[X]) (n : ℕ)
    (x : Fin (n+1) → ℝ) (hp : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (hmono : StrictMono x) (hneg : ∀ i, x i ≤ 0)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    (∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → z.im = 0) ∧
      p.roots.Nodup ∧ ∀ r ∈ p.roots, r < 0 := by
  obtain ⟨hc, hn, hr⟩ := alternating_root_count p n x hp hdegree hmono hneg hsign
  exact ⟨all_complex_roots_real p hp hc, hn, hr⟩

theorem exact_roots_of_alternation (p : ℝ[X]) (n : ℕ)
    (x : Fin (n+1) → ℝ) (hp : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (hmono : StrictMono x) (hneg : ∀ i, x i ≤ 0)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    (∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → z.im = 0) ∧
      p.natDegree = n ∧ p.roots.card = n ∧ p.roots.Nodup ∧ ∀ r ∈ p.roots, r < 0 := by
  obtain ⟨hd,hc,hn,hr⟩ := alternating_root_count_exact p n x hp hdegree hmono hneg hsign
  exact ⟨all_complex_roots_real p hp (hc.trans hd.symm),hd,hc,hn,hr⟩

#print axioms ShankarRoots.exact_roots_of_alternation
#print axioms ShankarRoots.coefficient_numerator
#print axioms ShankarRoots.differential_elimination
#print axioms ShankarRoots.root_sign_transfer
#print axioms ShankarRoots.real_rooted_of_alternation

/-! A general Rolle-chain lemma and the manuscript's specific auxiliary polynomial. -/

theorem extend_strictMono {n : ℕ} (a b : ℝ) (r : Fin n → ℝ)
    (hab : a < b) (hm : StrictMono r) (hr : ∀ i, a < r i ∧ r i < b) :
    StrictMono (Fin.cons a (Fin.snoc r b) : Fin (n+2) → ℝ) := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i, hi⟩
  · subst hi
    have hj : j ≠ 0 := ne_of_gt hij
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · simpa using (hr j).1
    · simpa using hab
  · subst hi
    have hj : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    simp only [Fin.cons_succ]
    have hij' : i < j := by simpa using hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · simpa using hm (Fin.castSucc_lt_castSucc_iff.mp hij')
      · simpa using (hr i).2
    · exact (not_lt_of_ge (Fin.le_last j) hij').elim

theorem ordered_derivative_roots (p : ℝ[X]) (k : ℕ) (a b : ℝ)
    (hab : a < b)
    (he : ∀ j ≤ k, ((Polynomial.derivative^[j]) p).eval a = 0 ∧
      ((Polynomial.derivative^[j]) p).eval b = 0) :
    ∃ r : Fin k → ℝ, StrictMono r ∧
      ∀ i, a < r i ∧ r i < b ∧ ((Polynomial.derivative^[k]) p).eval (r i) = 0 := by
  have aux : ∀ j : ℕ, j ≤ k → ∃ r : Fin j → ℝ, StrictMono r ∧
      ∀ i, a < r i ∧ r i < b ∧ ((Polynomial.derivative^[j]) p).eval (r i) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ j ih =>
      intro hj
      obtain ⟨r, hm, hr⟩ := ih (by omega)
      let q := (Polynomial.derivative^[j]) p
      let x : Fin (j+2) → ℝ := Fin.cons a (Fin.snoc r b)
      have hx := extend_strictMono a b r hab hm (fun i => ⟨(hr i).1, (hr i).2.1⟩)
      have hfirst : x 0 = a := by simp [x]
      have hlast : x (Fin.last (j+1)) = b := by
        change (Fin.snoc r b : Fin (j+1) → ℝ) (Fin.last j) = b
        simp
      have hzero : ∀ i, q.eval (x i) = 0 := by
        intro i
        rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i, hi⟩
        · subst hi
          rw [hfirst]
          exact (he j (by omega)).1
        · subst hi
          rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
          · simpa [x, q] using (hr i).2.2
          · change q.eval ((Fin.snoc r b : Fin (j+1) → ℝ) (Fin.last j)) = 0
            rw [Fin.snoc_last]
            exact (he j (by omega)).2
      have hz : ∀ i : Fin (j+1), ∃ y : ℝ,
          x i.castSucc < y ∧ y < x i.succ ∧ q.derivative.eval y = 0 := by
        intro i
        obtain ⟨y, hy, hz⟩ := exists_hasDerivAt_eq_zero
          (hx (Fin.castSucc_lt_succ i)) q.continuous.continuousOn
          ((hzero _).trans (hzero _).symm) (fun z _ => q.hasDerivAt z)
        exact ⟨y, hy.1, hy.2, hz⟩
      choose y hlo hhi hz using hz
      refine ⟨y, ?_, ?_⟩
      · intro i l hil
        have hle : i.succ ≤ l.castSucc := by
          change i.val+1 ≤ l.val
          change i.val < l.val at hil
          omega
        exact (hhi i).trans_le (hx.monotone hle) |>.trans (hlo l)
      · intro i
        refine ⟨?_, ?_, ?_⟩
        · rw [← hfirst]
          exact (hx.monotone (Fin.zero_le _)).trans_lt (hlo i)
        · rw [← hlast]
          exact (hhi i).trans_le (hx.monotone (Fin.le_last _))
        · rw [Function.iterate_succ_apply']
          exact hz i
  exact aux k le_rfl

def auxH (k : ℕ) : ℝ[X] :=
  ∑ d ∈ Finset.range (k+1),
    C (((2*k).choose d : ℝ) * ((k+2).choose (d+2) : ℝ)) * X^d

def seed (k : ℕ) : ℝ[X] := X^(k+2) * (X + C 1)^(2*k)

theorem seed_endpoints (k j : ℕ) (hk : 0 < k) (hj : j ≤ k) :
    ((Polynomial.derivative^[j]) (seed k)).eval (-1) = 0 ∧
      ((Polynomial.derivative^[j]) (seed k)).eval 0 = 0 := by
  have h1 : (X+C (1:ℝ))^(2*k) ∣ seed k := by
    unfold seed
    exact dvd_mul_left _ _
  have h2 : (X : ℝ[X])^(k+2) ∣ seed k := by
    unfold seed
    exact dvd_mul_right _ _
  obtain ⟨f, hf⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j h1
  obtain ⟨g, hg⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j h2
  constructor
  · rw [hf, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel,
      zero_pow (show 2*k-j ≠ 0 by omega), zero_mul]
  · rw [hg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (show k+2-j ≠ 0 by omega), zero_mul]

theorem seed_scalar (k d : ℕ) (hd : d ≤ k) :
    k.choose d * (k+2).descFactorial (k-d) * (2*k).descFactorial d =
      k.factorial * ((2*k).choose d * (k+2).choose (d+2)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have hs : (k+2).choose (k-d) = (k+2).choose (d+2) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hs]
  calc
    _ = (k.choose d * d.factorial * (k-d).factorial) *
        ((2*k).choose d * (k+2).choose (d+2)) := by ac_rfl
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hd]

theorem seed_derivative_eval (k : ℕ) (t : ℝ) (ht : t+1 ≠ 0) :
    ((Polynomial.derivative^[k]) (seed k)).eval t =
      (k.factorial : ℝ) * t^2 * (t+1)^(2*k) * (auxH k).eval (t/(t+1)) := by
  unfold seed auxH
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finset_sum,
    Polynomial.eval_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.iterate_derivative_X_add_pow]
  simp only [Polynomial.eval_smul, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_natCast]
  have hscalar : (k.choose d : ℝ) * ((k+2).descFactorial (k-d) : ℝ) *
      ((2*k).descFactorial d : ℝ) =
      (k.factorial : ℝ) * (((2*k).choose d : ℝ) * ((k+2).choose (d+2) : ℝ)) := by
    exact_mod_cast seed_scalar k d hd'
  have hpow : t^(k+2-(k-d)) = t^2*t^d := by
    rw [show k+2-(k-d)=2+d by omega, pow_add]
  have hpow2 : (t+1)^(2*k) = (t+1)^(2*k-d)*(t+1)^d := by
    rw [← pow_add, show 2*k-d+d=2*k by omega]
  rw [hpow]
  calc
    _ = ((k.choose d : ℝ) * ((k+2).descFactorial (k-d) : ℝ) *
          ((2*k).descFactorial d : ℝ)) * (t^2*t^d*(t+1)^(2*k-d)) := by ring
    _ = (k.factorial : ℝ) * (((2*k).choose d : ℝ) * ((k+2).choose (d+2) : ℝ)) *
          (t^2*t^d*(t+1)^(2*k-d)) := by rw [hscalar]
    _ = _ := by
      rw [hpow2, div_pow]
      field_simp
      ring

theorem auxH_degree_le (k : ℕ) : (auxH k).natDegree ≤ k := by
  unfold auxH
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  have hd' : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
  exact hd'

theorem auxH_zero_eval (k : ℕ) : (auxH k).eval 0 = ((k+2).choose 2 : ℝ) := by
  unfold auxH
  rw [Polynomial.eval_finset_sum, Finset.sum_eq_single 0]
  · simp
  · intro d _ hd
    simp [zero_pow hd]
  · simp

theorem auxH_ne_zero (k : ℕ) : auxH k ≠ 0 := by
  intro h
  have hh := auxH_zero_eval k
  rw [h, Polynomial.eval_zero] at hh
  have hp : 0 < ((k+2).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ k+2 by omega)
  linarith

theorem auxH_ordered_roots (k : ℕ) (hk : 0 < k) :
    ∃ r : Fin k → ℝ, StrictMono r ∧ ∀ i, r i < 0 ∧ (auxH k).eval (r i) = 0 := by
  obtain ⟨t, hm, hr⟩ := ordered_derivative_roots (seed k) k (-1) 0 (by norm_num)
    (fun j hj => seed_endpoints k j hk hj)
  let r : Fin k → ℝ := fun i => t i/(t i+1)
  refine ⟨r, ?_, ?_⟩
  · intro i j hij
    change t i/(t i+1) < t j/(t j+1)
    apply (div_lt_div_iff₀ (by linarith [(hr i).1]) (by linarith [(hr j).1])).2
    nlinarith only [hm hij]
  · intro i
    have ht : 0 < t i+1 := by linarith [(hr i).1]
    refine ⟨div_neg_of_neg_of_pos (hr i).2.1 ht, ?_⟩
    have h := seed_derivative_eval k (t i) (ne_of_gt ht)
    rw [(hr i).2.2] at h
    have hfac : (k.factorial : ℝ) * (t i)^2 * (t i+1)^(2*k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)
        (pow_ne_zero _ (ne_of_lt (hr i).2.1))) (pow_ne_zero _ (ne_of_gt ht))
    exact (mul_eq_zero.mp h.symm).resolve_left hfac

theorem auxH_real_simple (k : ℕ) (hk : 0 < k) :
    (auxH k).natDegree = k ∧ (auxH k).roots.card = k ∧
    (auxH k).roots.Nodup ∧ (∀ r ∈ (auxH k).roots, r < 0) ∧
    (∀ z : ℂ, ((auxH k).map Complex.ofRealHom).eval z = 0 → z.im = 0) := by
  classical
  obtain ⟨r, hm, hr⟩ := auxH_ordered_roots k hk
  let s : Finset ℝ := Finset.univ.image r
  have hc : s.card = k := by
    change (Finset.univ.image r).card = k
    rw [Finset.card_image_of_injective _ hm.injective]
    simp
  have hsub : s.val ⊆ (auxH k).roots := by
    intro y hy
    have hy' : y ∈ Finset.univ.image r := hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy'
    exact (Polynomial.mem_roots (auxH_ne_zero k)).2 (hr i).2
  have hle : s.val ≤ (auxH k).roots := Finset.val_le_iff_val_subset.2 hsub
  have hlow : s.card ≤ (auxH k).roots.card := Multiset.card_le_card hle
  have hupper := Polynomial.card_roots' (auxH k)
  have hdeg := auxH_degree_le k
  have hdeq : (auxH k).natDegree = k := by omega
  have hre : (auxH k).roots.card = k := by omega
  have hall : s.val = (auxH k).roots := Multiset.eq_of_le_of_card_le hle (by
    change (auxH k).roots.card ≤ s.card
    omega)
  refine ⟨hdeq, hre, ?_, ?_, all_complex_roots_real _ (auxH_ne_zero k) (hre.trans hdeq.symm)⟩
  · rw [← hall]
    exact s.nodup
  · intro y hy
    rw [← hall] at hy
    have hy' : y ∈ Finset.univ.image r := hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy'
    exact (hr i).1

#print axioms ShankarRoots.ordered_derivative_roots
#print axioms ShankarRoots.seed_derivative_eval
#print axioms ShankarRoots.auxH_real_simple

end ShankarRoots
