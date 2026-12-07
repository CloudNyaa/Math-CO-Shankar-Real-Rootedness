import ShankarCoefficients

/-!
# Finish the real-rootedness argument for the explicit coefficient polynomial

This file proves the reciprocal-square moment identity from a product of
linear factors, the derivative sign alternation, and the all-k conclusion
for explicitB. ShankarBridge proves the equality with the original word
polynomial, and ShankarAudit exports the strengthened paper-level results.
-/
noncomputable section
namespace ShankarAnalytic
open Polynomial
open ShankarRoots ShankarCoefficients

def rootProd (s : Finset ℝ) : ℝ[X] := ∏ r ∈ s, (X-C r)

private theorem linear_coeff_zero (p : ℝ[X]) (r : ℝ) :
    ((X-C r)*p).coeff 0 = -r*p.coeff 0 := by
  rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul]
  ring

private theorem linear_coeff_succ (p : ℝ[X]) (r : ℝ) (n : ℕ) :
    ((X-C r)*p).coeff (n+1) = p.coeff n-r*p.coeff (n+1) := by
  rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]

theorem rootProd_moment (s : Finset ℝ) (hs : ∀ r ∈ s, r ≠ 0) :
    (rootProd s).coeff 1 ^ 2 - 2*(rootProd s).coeff 0*(rootProd s).coeff 2 =
      (rootProd s).coeff 0 ^ 2 * ∑ r ∈ s, (1:ℝ)/r^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootProd, Polynomial.coeff_one]
  | @insert r s hr ih =>
    have hr0 : r ≠ 0 := hs r (Finset.mem_insert_self _ _)
    have hrest : ∀ a ∈ s, a ≠ 0 :=
      fun a ha => hs a (Finset.mem_insert_of_mem ha)
    have he : rootProd (insert r s) = (X-C r)*rootProd s := by
      simp [rootProd, Finset.prod_insert hr]
    rw [he, Finset.sum_insert hr, linear_coeff_zero,
      show (1:ℕ)=0+1 by rfl, linear_coeff_succ,
      show (2:ℕ)=1+1 by rfl, linear_coeff_succ]
    calc
      _ = (rootProd s).coeff 0 ^ 2 + r^2 *
          ((rootProd s).coeff 1 ^ 2 - 2*(rootProd s).coeff 0*(rootProd s).coeff 2) := by ring
      _ = _ := by
        rw [ih hrest]
        field_simp [hr0]
        ring

theorem split_factor (p : ℝ[X]) (hc : p.roots.card = p.natDegree)
    (hn : p.roots.Nodup) :
    C p.leadingCoeff * rootProd p.roots.toFinset = p := by
  classical
  have hval : p.roots.toFinset.val = p.roots := Multiset.dedup_eq_self.mpr hn
  change C p.leadingCoeff * (p.roots.toFinset.val.map (fun r => X-C r)).prod = p
  rw [hval]
  exact Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc

theorem split_moment (p : ℝ[X]) (hc : p.roots.card = p.natDegree)
    (hn : p.roots.Nodup) (hzero : ∀ r ∈ p.roots, r ≠ 0) :
    p.coeff 1 ^ 2 - 2*p.coeff 0*p.coeff 2 =
      p.coeff 0 ^ 2 * ∑ r ∈ p.roots.toFinset, (1:ℝ)/r^2 := by
  classical
  have hf := split_factor p hc hn
  have hcoeff (i : ℕ) : p.coeff i = p.leadingCoeff * (rootProd p.roots.toFinset).coeff i := by
    have h := congrArg (fun q : ℝ[X] => q.coeff i) hf.symm
    simpa only [coeff_C_mul] using h
  have hm := rootProd_moment p.roots.toFinset (fun r hr => hzero r (Multiset.mem_toFinset.mp hr))
  rw [hcoeff 0, hcoeff 1, hcoeff 2]
  linear_combination p.leadingCoeff^2 * hm

theorem auxiliary_moment (k : ℕ) (hk : 0 < k) :
    ∑ r ∈ (auxH k).roots.toFinset, (1:ℝ)/r^2 = moment k := by
  classical
  obtain ⟨hd,hc,hn,hneg,_⟩ := auxH_real_simple k hk
  let p := auxH k
  have h0 : 0 < p.coeff 0 := by
    change 0 < (auxH k).coeff 0
    rw [auxH_coeff]
    simp only [hcoef, chooseR, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add]
    exact_mod_cast Nat.choose_pos (show 2 ≤ k+2 by omega)
  have h1 : p.coeff 1 = 2*(k:ℝ)^2/3 * p.coeff 0 := by
    have h := hcoef_recurrence k 0
    norm_num at h
    change (auxH k).coeff 1 = _
    rw [auxH_coeff, show p.coeff 0 = hcoef k 0 from auxH_coeff k 0]
    linear_combination (1/3:ℝ)*h
  have h2 : p.coeff 2 = ((2*(k:ℝ)-1)*((k:ℝ)-1)/8)*p.coeff 1 := by
    have h := hcoef_recurrence k 1
    norm_num at h
    change (auxH k).coeff 2 = _
    rw [auxH_coeff, show p.coeff 1 = hcoef k 1 from auxH_coeff k 1]
    linear_combination (1/8:ℝ)*h
  have hv : p.coeff 1^2 - 2*p.coeff 0*p.coeff 2 = p.coeff 0^2 * moment k := by
    rw [h2,h1]
    unfold moment
    ring
  have hm := split_moment p (hc.trans hd.symm) hn (fun r hr => ne_of_lt (hneg r hr))
  have he : p.coeff 0^2 * (∑ r ∈ p.roots.toFinset, (1:ℝ)/r^2) =
      p.coeff 0^2 * moment k := hm.symm.trans hv
  exact mul_left_cancel₀ (pow_ne_zero _ h0.ne') he

theorem auxiliary_individual_bound (k : ℕ) (hk : 0 < k) (r : ℝ)
    (hr : r ∈ (auxH k).roots) :
    1/r^2 ≤ moment k := by
  classical
  rw [← auxiliary_moment k hk]
  exact Finset.single_le_sum (fun b _ => div_nonneg zero_le_one (sq_nonneg b))
    (Multiset.mem_toFinset.mpr hr)

theorem derivative_at_root (p : ℝ[X]) (hc : p.roots.card = p.natDegree)
    (hn : p.roots.Nodup) (r : ℝ) (hr : r ∈ p.roots) :
    p.derivative.eval r =
      p.leadingCoeff * ∏ a ∈ p.roots.toFinset.erase r, (r-a) := by
  classical
  have hfac := split_factor p hc hn
  have hr' : r ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr hr
  let q : ℝ[X] := rootProd (p.roots.toFinset.erase r)
  have hp : p = C p.leadingCoeff * ((X-C r)*q) := by
    calc
      p = C p.leadingCoeff * rootProd p.roots.toFinset := hfac.symm
      _ = _ := by
        congr 1
        exact (Finset.mul_prod_erase _ (fun a : ℝ => (X-C a : ℝ[X])) hr').symm
  have he := congrArg (fun z : ℝ[X] => z.derivative.eval r) hp
  simpa [derivative_C_mul, derivative_mul, q, rootProd, Polynomial.eval_prod] using he

theorem derivative_adjacent (p : ℝ[X]) (hp : p ≠ 0)
    (hc : p.roots.card = p.natDegree) (hn : p.roots.Nodup)
    (a b : ℝ) (ha : a ∈ p.roots) (hb : b ∈ p.roots) (hab : a < b)
    (hgap : ∀ r ∈ p.roots, r ≤ a ∨ b ≤ r) :
    p.derivative.eval a * p.derivative.eval b < 0 := by
  classical
  let s := p.roots.toFinset
  let t := (s.erase a).erase b
  have ha' : a ∈ s := Multiset.mem_toFinset.mpr ha
  have hb' : b ∈ s := Multiset.mem_toFinset.mpr hb
  have hba : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.ne',hb'⟩
  have hab' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab.ne,ha'⟩
  have ht : (s.erase b).erase a = t := by
    ext x
    simp only [t, Finset.mem_erase]
    tauto
  have hpa : (∏ r ∈ s.erase a, (a-r)) = (a-b)*(∏ r ∈ t, (a-r)) :=
    (Finset.mul_prod_erase _ _ hba).symm
  have hpb : (∏ r ∈ s.erase b, (b-r)) = (b-a)*(∏ r ∈ t, (b-r)) := by
    rw [← Finset.mul_prod_erase _ _ hab',ht]
  have hprod : 0 < (∏ r ∈ t, (a-r)) * (∏ r ∈ t, (b-r)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_pos
    intro r hr
    have hh := Finset.mem_erase.mp hr
    have hh' := Finset.mem_erase.mp hh.2
    have hr0 : r ∈ p.roots := Multiset.mem_toFinset.mp hh'.2
    rcases hgap r hr0 with h | h
    · have h₁ : r < a := lt_of_le_of_ne h hh'.1
      exact mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans hab))
    · have h₁ : b < r := lt_of_le_of_ne h hh.1.symm
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hab.trans h₁)) (sub_neg.mpr h₁)
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  calc
    _ = (p.leadingCoeff*((a-b)*(∏ r ∈ t, (a-r)))) *
        (p.leadingCoeff*((b-a)*(∏ r ∈ t, (b-r)))) := by
      rw [derivative_at_root p hc hn a ha, derivative_at_root p hc hn b hb]
      change (p.leadingCoeff*(∏ r ∈ s.erase a, (a-r))) *
          (p.leadingCoeff*(∏ r ∈ s.erase b, (b-r))) = _
      rw [hpa,hpb]
    _ = -(p.leadingCoeff^2*(b-a)^2 *
        ((∏ r ∈ t, (a-r))*(∏ r ∈ t, (b-r)))) := by ring
    _ < 0 := neg_neg_of_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hlead)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne'))) hprod)

theorem derivative_largest (p : ℝ[X]) (hc : p.roots.card = p.natDegree)
    (hn : p.roots.Nodup) (hpos : 0 < p.leadingCoeff)
    (a : ℝ) (ha : a ∈ p.roots) (hmax : ∀ r ∈ p.roots, r ≤ a) :
    0 < p.derivative.eval a := by
  classical
  rw [derivative_at_root p hc hn a ha]
  apply mul_pos hpos
  apply Finset.prod_pos
  intro r hr
  have hh := Finset.mem_erase.mp hr
  exact sub_pos.mpr (lt_of_le_of_ne (hmax r (Multiset.mem_toFinset.mp hh.2)) hh.1)

theorem aux_leading_pos (k : ℕ) (hk : 0 < k) : 0 < (auxH k).leadingCoeff := by
  have hd := (auxH_real_simple k hk).1
  rw [Polynomial.leadingCoeff, hd, auxH_coeff]
  unfold hcoef chooseR
  apply mul_pos
  · exact_mod_cast Nat.choose_pos (show k ≤ 2*k by omega)
  · exact_mod_cast Nat.choose_pos (show k+2 ≤ k+2 by omega)

theorem explicitB_degree_le (k : ℕ) : (explicitB k).natDegree ≤ k := by
  unfold explicitB
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)

theorem explicitB_eval_zero (k : ℕ) : (explicitB k).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, explicitB_coeff, if_pos (Nat.zero_le _)]
  simp [bcoef, chooseR, prevChoose, prev2Choose]

theorem explicitB_ne_zero (k : ℕ) : explicitB k ≠ 0 := by
  intro h
  have he := explicitB_eval_zero k
  rw [h, Polynomial.eval_zero] at he
  norm_num at he

theorem denom_pos (k : ℕ) (hk : 2 ≤ k) : 0 < denom k := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 0 < (k:ℝ) := by linarith
  have h₂ : 0 < 2*(k:ℝ)-1 := by linarith
  unfold denom
  positivity

theorem explicitB_root_sign (k : ℕ) (hk : 6 ≤ k) (r : ℝ)
    (hr : r ∈ (auxH k).roots) :
    (0 < (explicitB k).eval r ↔ (auxH k).derivative.eval r < 0) ∧
      ((explicitB k).eval r < 0 ↔ 0 < (auxH k).derivative.eval r) := by
  have hp := auxH_ne_zero k
  have hk0 : 0 < k := by omega
  have hneg := (auxH_real_simple k hk0).2.2.2.1 r hr
  have hroot := (Polynomial.mem_roots hp).mp hr
  have he := explicitB_at_aux_root k (by omega) r hroot
  exact root_sign_transfer (k:ℝ) r (denom k) _ _ (by exact_mod_cast hk) hneg
    (auxiliary_individual_bound k hk0 r hr) (denom_pos k (by omega)) (by linear_combination he)

theorem snoc_strictMono {k : ℕ} (r : Fin k → ℝ) (hm : StrictMono r)
    (hn : ∀ i, r i < 0) : StrictMono (Fin.snoc r 0 : Fin (k+1) → ℝ) := by
  intro i j hij
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩ | rfl
    · simpa using hm (Fin.castSucc_lt_castSucc_iff.mp hij)
    · simpa using hn i
  · exact (not_lt_of_ge (Fin.le_last j) hij).elim

theorem explicitB_large_sign_intervals (k : ℕ) (hk : 6 ≤ k) :
    ∃ r : Fin k → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      (∀ i, r i ∈ (auxH k).roots) ∧
      (∀ a ∈ (auxH k).roots, ∃ i, r i = a) ∧
      ∀ i : Fin k, (explicitB k).eval ((Fin.snoc r (0 : ℝ) : Fin (k+1) → ℝ) i.castSucc) *
        (explicitB k).eval ((Fin.snoc r (0 : ℝ) : Fin (k+1) → ℝ) i.succ) < 0 := by
  classical
  have hk0 : 0 < k := by omega
  let H := auxH k
  obtain ⟨hd,hc,hn,_,_⟩ := auxH_real_simple k hk0
  obtain ⟨r,hm,hr⟩ := auxH_ordered_roots k hk0
  have hmem (i : Fin k) : r i ∈ H.roots := (Polynomial.mem_roots (auxH_ne_zero k)).mpr (hr i).2
  let s : Finset ℝ := Finset.univ.image r
  have hsub : s ⊆ H.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr (hmem i)
  have hs : s.card = k := by
    change (Finset.univ.image r).card = k
    rw [Finset.card_image_of_injective _ hm.injective]
    simp
  have hcs : H.roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hn]
    exact hc
  have hset := Finset.eq_of_subset_of_card_le hsub (by rw [hs,hcs])
  have hall (a : ℝ) (ha : a ∈ H.roots) : ∃ j, r j = a := by
    have hh : a ∈ H.roots.toFinset := Multiset.mem_toFinset.mpr ha
    rw [← hset] at hh
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hh
    exact ⟨j,hj⟩
  let x : Fin (k+1) → ℝ := Fin.snoc r 0
  refine ⟨r,hm,fun i => (hr i).1,hmem,hall,?_⟩
  change ∀ i : Fin k, (explicitB k).eval (x i.castSucc) *
    (explicitB k).eval (x i.succ) < 0
  intro i
  have hi : x i.castSucc = r i := by simp [x]
  rw [hi]
  rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨j,hj⟩ | hj
  · have hnext : j.val = i.val+1 := by
      have h := congrArg Fin.val hj
      change i.val + 1 = j.val at h
      exact h.symm
    have hij : i < j := by change i.val < j.val; omega
    rw [hj, show x j.castSucc = r j from by simp [x]]
    have hgap (a : ℝ) (ha : a ∈ H.roots) : a ≤ r i ∨ r j ≤ a := by
      obtain ⟨l,rfl⟩ := hall a ha
      have hl : l ≤ i ∨ j ≤ l := by
        change l.val ≤ i.val ∨ j.val ≤ l.val
        omega
      exact hl.imp (fun h => hm.monotone h) (fun h => hm.monotone h)
    have hder := derivative_adjacent H (auxH_ne_zero k) (hc.trans hd.symm) hn
      (r i) (r j) (hmem i) (hmem j) (hm hij) hgap
    have hsi := explicitB_root_sign k hk (r i) (hmem i)
    have hsj := explicitB_root_sign k hk (r j) (hmem j)
    rcases mul_neg_iff.mp hder with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact mul_neg_of_neg_of_pos (hsi.2.mpr ha) (hsj.1.mpr hb)
    · exact mul_neg_of_pos_of_neg (hsi.1.mpr ha) (hsj.2.mpr hb)
  · have hlast : i.val+1 = k := by
      have h := congrArg Fin.val hj
      simpa only [Fin.val_succ, Fin.val_last] using h
    rw [hj, show x (Fin.last k) = 0 from by simp [x], explicitB_eval_zero, mul_one]
    have hmax (a : ℝ) (ha : a ∈ H.roots) : a ≤ r i := by
      obtain ⟨l,rfl⟩ := hall a ha
      apply hm.monotone
      change l.val ≤ i.val
      have := l.isLt
      omega
    exact (explicitB_root_sign k hk (r i) (hmem i)).2.mpr
      (derivative_largest H (hc.trans hd.symm) hn (aux_leading_pos k hk0) (r i) (hmem i) hmax)

theorem explicitB_large_exact (k : ℕ) (hk : 6 ≤ k) :
    (∀ z : ℂ, ((explicitB k).map Complex.ofRealHom).eval z = 0 → z.im = 0) ∧
      (explicitB k).natDegree = k ∧ (explicitB k).roots.card = k ∧
      (explicitB k).roots.Nodup ∧ ∀ r ∈ (explicitB k).roots, r < 0 := by
  obtain ⟨r,hm,hn,_,_,hsign⟩ := explicitB_large_sign_intervals k hk
  let x : Fin (k+1) → ℝ := Fin.snoc r 0
  have hx : StrictMono x := snoc_strictMono r hm hn
  have hxneg : ∀ i, x i ≤ 0 := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩ | rfl
    · simpa [x] using (hn i).le
    · simp [x]
  exact exact_roots_of_alternation (explicitB k) k x (explicitB_ne_zero k)
    (explicitB_degree_le k) hx hxneg hsign

/-- Strict interlacing in the manuscript: the auxiliary roots are ordered
and exhausted by r; every successive gap, including the last gap to zero,
contains a root of explicitB. There are exactly k simple roots of explicitB,
so these disjoint gaps each contain exactly one and exhaust all its roots. -/
theorem explicitB_strict_interlacing (k : ℕ) (hk : 6 ≤ k) :
    ∃ r : Fin k → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      (∀ a : ℝ, a ∈ (auxH k).roots ↔ ∃ i, r i = a) ∧
      (∀ i : Fin k, ∃ b : ℝ, b ∈ (explicitB k).roots ∧
        r i < b ∧ b < (Fin.snoc r (0 : ℝ) : Fin (k+1) → ℝ) i.succ) ∧
      (explicitB k).roots.card = k ∧ (explicitB k).roots.Nodup := by
  obtain ⟨r,hm,hn,hmem,hall,hsign⟩ := explicitB_large_sign_intervals k hk
  have h := explicitB_large_exact k hk
  refine ⟨r,hm,hn,?_,?_,h.2.2.1,h.2.2.2.1⟩
  · intro a
    constructor
    · exact hall a
    · rintro ⟨i,rfl⟩
      exact hmem i
  · intro i
    have hx := snoc_strictMono r hm hn
    obtain ⟨b,hlo,hhi,hzero⟩ := zero_between (explicitB k).continuous
      (hx (Fin.castSucc_lt_succ i)) (hsign i)
    exact ⟨b,(Polynomial.mem_roots (explicitB_ne_zero k)).mpr hzero,
      by simpa using hlo,hhi⟩

#print axioms ShankarAnalytic.explicitB_large_sign_intervals
#print axioms ShankarAnalytic.explicitB_strict_interlacing

theorem explicitB_small_one : explicitB 1 = 1 := by
  norm_num [explicitB, Finset.sum_range_succ, bcoef, chooseR, prevChoose, prev2Choose, Nat.choose]

theorem explicitB_small_two : explicitB 2 = (1+X)^2 := by
  norm_num [explicitB, Finset.sum_range_succ, bcoef, chooseR, prevChoose, prev2Choose, Nat.choose]
  have hc : (C (2:ℝ) : ℝ[X]) = 2 := Polynomial.C_eq_natCast 2
  rw [hc]
  ring

theorem explicitB_small_three_exact :
    (∀ z : ℂ, ((explicitB 3).map Complex.ofRealHom).eval z = 0 → z.im = 0) ∧
      (explicitB 3).natDegree = 3 ∧ (explicitB 3).roots.card = 3 ∧
      (explicitB 3).roots.Nodup ∧ ∀ r ∈ (explicitB 3).roots, r < 0 := by
  let x : Fin 4 → ℝ := fun i => match i.val with
    | 0 => -2
    | 1 => -1
    | 2 => -1/3
    | _ => 0
  have h := exact_roots_of_alternation (explicitB 3) 3 x (explicitB_ne_zero 3)
    (explicitB_degree_le 3) (by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> norm_num [x, Fin.succ, Fin.castSucc]) (by
      intro i
      fin_cases i <;> norm_num [x, Fin.succ, Fin.castSucc]) (by
      intro i
      fin_cases i <;> norm_num [x, Fin.succ, Fin.castSucc, explicitB, Polynomial.eval_finset_sum,
        Finset.sum_range_succ, bcoef, chooseR, prevChoose, prev2Choose, Nat.choose])
  exact h

theorem explicitB_small_four_exact :
    (∀ z : ℂ, ((explicitB 4).map Complex.ofRealHom).eval z = 0 → z.im = 0) ∧
      (explicitB 4).natDegree = 4 ∧ (explicitB 4).roots.card = 4 ∧
      (explicitB 4).roots.Nodup ∧ ∀ r ∈ (explicitB 4).roots, r < 0 := by
  let x : Fin 5 → ℝ := fun i => match i.val with
    | 0 => -3
    | 1 => -1
    | 2 => -1/2
    | 3 => -1/4
    | _ => 0
  have h := exact_roots_of_alternation (explicitB 4) 4 x (explicitB_ne_zero 4)
    (explicitB_degree_le 4) (by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> norm_num [x, Fin.succ, Fin.castSucc]) (by
      intro i
      fin_cases i <;> norm_num [x, Fin.succ, Fin.castSucc]) (by
      intro i
      fin_cases i <;> norm_num [x, Fin.succ, Fin.castSucc, explicitB, Polynomial.eval_finset_sum,
        Finset.sum_range_succ, bcoef, chooseR, prevChoose, prev2Choose, Nat.choose])
  exact h

theorem explicitB_small_five_exact :
    (∀ z : ℂ, ((explicitB 5).map Complex.ofRealHom).eval z = 0 → z.im = 0) ∧
      (explicitB 5).natDegree = 5 ∧ (explicitB 5).roots.card = 5 ∧
      (explicitB 5).roots.Nodup ∧ ∀ r ∈ (explicitB 5).roots, r < 0 := by
  let x : Fin 6 → ℝ := fun i => match i.val with
    | 0 => -3
    | 1 => -2
    | 2 => -1/2
    | 3 => -1/3
    | 4 => -1/6
    | _ => 0
  have h := exact_roots_of_alternation (explicitB 5) 5 x (explicitB_ne_zero 5)
    (explicitB_degree_le 5) (by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> norm_num [x, Fin.succ, Fin.castSucc]) (by
      intro i
      fin_cases i <;> norm_num [x, Fin.succ, Fin.castSucc]) (by
      intro i
      fin_cases i <;> norm_num [x, Fin.succ, Fin.castSucc, explicitB, Polynomial.eval_finset_sum,
        Finset.sum_range_succ, bcoef, chooseR, prevChoose, prev2Choose, Nat.choose])
  exact h

theorem explicitB_large (k : ℕ) (hk : 6 ≤ k) :
    (∀ z : ℂ, ((explicitB k).map Complex.ofRealHom).eval z = 0 → z.im = 0) ∧
      (explicitB k).roots.Nodup ∧ ∀ r ∈ (explicitB k).roots, r < 0 := by
  have h := explicitB_large_exact k hk
  exact ⟨h.1,h.2.2.2⟩

theorem explicitB_small_three :
    ∀ z : ℂ, ((explicitB 3).map Complex.ofRealHom).eval z = 0 → z.im = 0 :=
  explicitB_small_three_exact.1

theorem explicitB_small_four :
    ∀ z : ℂ, ((explicitB 4).map Complex.ofRealHom).eval z = 0 → z.im = 0 :=
  explicitB_small_four_exact.1

theorem explicitB_small_five :
    ∀ z : ℂ, ((explicitB 5).map Complex.ofRealHom).eval z = 0 → z.im = 0 :=
  explicitB_small_five_exact.1

theorem explicitB_exact_negative (k : ℕ) (hk : 3 ≤ k) :
    (∀ z : ℂ, ((explicitB k).map Complex.ofRealHom).eval z = 0 → z.im = 0) ∧
      (explicitB k).natDegree = k ∧ (explicitB k).roots.card = k ∧
      (explicitB k).roots.Nodup ∧ ∀ r ∈ (explicitB k).roots, r < 0 := by
  by_cases h : 6 ≤ k
  · exact explicitB_large_exact k h
  · interval_cases k
    · exact explicitB_small_three_exact
    · exact explicitB_small_four_exact
    · exact explicitB_small_five_exact

theorem explicitB_real_rooted (k : ℕ) (hk : 0 < k) :
    ∀ z : ℂ, ((explicitB k).map Complex.ofRealHom).eval z = 0 → z.im = 0 := by
  by_cases h : 6 ≤ k
  · exact (explicitB_large k h).1
  · interval_cases k
    · intro z hz
      simp [explicitB_small_one] at hz
    · intro z hz
      rw [explicitB_small_two] at hz
      simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] at hz
      have he : (1:ℂ)+z = 0 := (pow_eq_zero hz)
      have hi := congrArg Complex.im he
      simpa using hi
    · exact explicitB_small_three
    · exact explicitB_small_four
    · exact explicitB_small_five

#print axioms ShankarAnalytic.auxiliary_moment
#print axioms ShankarAnalytic.derivative_adjacent
#print axioms ShankarAnalytic.explicitB_large
#print axioms ShankarAnalytic.explicitB_real_rooted
#print axioms ShankarAnalytic.explicitB_exact_negative

end ShankarAnalytic
