/-
Copyright 2026 Eonwoo Yoo.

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

public import Green44LargeSieve.Defs
import Mathlib

/-!
# Proof of `Green44.green_44.variants.less_than_sqrt`

We prove that if `2 ≤ p₀ < p₁ < ... < p₉₉₉` are primes with `p₉₉₉² < N` and we remove
`⌊pᵢ / 2⌋` residue classes modulo each `pᵢ` from `{1, ..., N}`, then the remaining set `R`
satisfies `10 * |R| ≤ N`.

The proof follows Gallagher's 1967 elementary large sieve argument on prime denominators:
1. For each prime `pᵢ`, discrete orthogonality modulo `pᵢ` and Cauchy–Schwarz on the
   non-removed residue classes give `∑_{a=1}^{pᵢ-1} |S(a/pᵢ)|² ≥ (1/2) |R|²`.
2. The Farey points `a/pᵢ` are `1/N`-separated inside `[1/(2N), 1 - 1/(2N)]`.
3. Applying the fundamental theorem of calculus and AM-GM to `|S(t)|²` on each interval
   `[a/pᵢ - 1/(2N), a/pᵢ + 1/(2N)]`, summing over these disjoint subintervals of `[0, 1]`,
   and evaluating the `[0, 1]` Parseval integrals yields `500 |R|² ≤ (1 + 4π) N |R|`.
-/

namespace Green44LargeSieve

open scoped BigOperators

private noncomputable def trigPoly (R : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ R, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

private noncomputable def normSqR (z : ℂ) : ℝ :=
  z.re ^ 2 + z.im ^ 2

private lemma normSqR_nonneg (z : ℂ) : 0 ≤ normSqR z := by
  unfold normSqR
  positivity

private lemma mul_conj_eq_ofReal_normSqR (z : ℂ) :
    z * starRingEnd ℂ z = (normSqR z : ℂ) := by
  apply Complex.ext
  · simp [normSqR, sq]
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

private lemma continuous_trigPoly (R : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (trigPoly R c) := by
  unfold trigPoly
  fun_prop

private lemma continuous_normSqR_comp {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun t => normSqR (f t)) := by
  unfold normSqR
  fun_prop

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2) =
        2 * ((s.card : ℝ) * (∑ x ∈ s, f x ^ 2) - (∑ x ∈ s, f x) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma trigPoly_mul_conj (R : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    (normSqR (trigPoly R c t) : ℂ) =
      ∑ n ∈ R, ∑ m ∈ R,
        c n * starRingEnd ℂ (c m) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
  rw [← mul_conj_eq_ofReal_normSqR]
  unfold trigPoly
  have hconj :
      starRingEnd ℂ (∑ m ∈ R, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) =
        ∑ m ∈ R, starRingEnd ℂ (c m) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  rw [hconj, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  calc
    c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) *
        (starRingEnd ℂ (c m) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))))
      = c n * starRingEnd ℂ (c m) *
          (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) := by ring
    _ = c n * starRingEnd ℂ (c m) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring

private lemma sum_exp_div_prime (p : ℕ) (hp : p.Prime) (k : ℤ) :
    (∑ a ∈ Finset.range p,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((a : ℝ) / (p : ℝ) : ℝ) : ℂ))) =
      if (p : ℤ) ∣ k then (p : ℂ) else 0 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ))
  have hterm : ∀ a : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((a : ℝ) / (p : ℝ) : ℝ) : ℂ)) = ζ ^ a := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hζ : ζ = 1 := by
      have hexp : 2 * Real.pi * Complex.I * (((p : ℤ) * q : ℤ) : ℂ) / (p : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hp_ne]
      rw [show ζ = Complex.exp (2 * Real.pi * Complex.I * (((p : ℤ) * q : ℤ) : ℂ) / (p : ℂ)) from rfl,
        hexp]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [show ζ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ)) from rfl,
        Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk_eq : (k : ℂ) = ((p : ℤ) * q : ℤ) := by
        have hmul : 2 * Real.pi * Complex.I * (k : ℂ) =
            2 * Real.pi * Complex.I * ((p : ℂ) * (q : ℂ)) := by
          have hq' := congr_arg (· * (p : ℂ)) hq
          rw [div_mul_cancel₀ _ hp_ne] at hq'
          linear_combination hq'
        have hcancel := mul_left_cancel₀ h2piI hmul
        push_cast
        exact hcancel
      have hk_int : k = (p : ℤ) * q := Int.cast_injective hk_eq
      exact hdvd ⟨q, hk_int⟩
    have hζ_pow : ζ ^ p = 1 := by
      rw [show ζ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ)) from rfl,
        ← Complex.exp_nat_mul]
      have hexp : (p : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hp_ne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hgeom := geom_sum_mul ζ p
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma lower_bound_per_prime (R : Finset ℕ) (p : ℕ) (hp : p.Prime)
    (A : Finset (ZMod p)) (hA : A.card = p / 2)
    (havoid : ∀ n ∈ R, (n : ZMod p) ∉ A) :
    (1 / 2 : ℝ) * (R.card : ℝ) ^ 2 ≤
      ∑ a ∈ Finset.Ico 1 p, normSqR (trigPoly R (fun _ => 1) ((a : ℝ) / (p : ℝ))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let cnt : ZMod p → ℕ := fun r => (R.filter (fun n : ℕ => (n : ZMod p) = r)).card
  have hparseval_mod :
      (∑ a ∈ Finset.range p, normSqR (trigPoly R (fun _ => 1) ((a : ℝ) / (p : ℝ)))) =
        (p : ℝ) * ∑ r : ZMod p, (cnt r : ℝ) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    have hrhs_eq :
        (p : ℂ) * ∑ r : ZMod p, (cnt r : ℂ) ^ 2 =
          ∑ n ∈ R, ∑ m ∈ R, (if (m : ZMod p) = (n : ZMod p) then (p : ℂ) else 0) := by
      have hcnt_cast : ∀ r : ZMod p,
          (cnt r : ℂ) = ∑ n ∈ R, if (n : ZMod p) = r then (1 : ℂ) else 0 := by
        intro r
        dsimp [cnt]
        rw [Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [sq, hcnt_cast, Finset.sum_mul_sum]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hinner :
          (∑ r : ZMod p, (p : ℂ) *
              ((if (n : ZMod p) = r then (1 : ℂ) else 0) *
                (if (m : ZMod p) = r then (1 : ℂ) else 0))) =
            ∑ r : ZMod p,
              if (n : ZMod p) = r then (if (m : ZMod p) = r then (p : ℂ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
      rw [hinner, Finset.sum_ite_eq]
      simp
    rw [hrhs_eq]
    calc
      (∑ a ∈ Finset.range p, (normSqR (trigPoly R (fun _ => 1) ((a : ℝ) / (p : ℝ))) : ℂ))
        = ∑ a ∈ Finset.range p, ∑ n ∈ R, ∑ m ∈ R,
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
              (((a : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [trigPoly_mul_conj]
            simp
      _ = ∑ n ∈ R, ∑ m ∈ R, ∑ a ∈ Finset.range p,
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
              (((a : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ n ∈ R, ∑ m ∈ R, (if (p : ℤ) ∣ ((n : ℤ) - (m : ℤ)) then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
            exact sum_exp_div_prime p hp ((n : ℤ) - (m : ℤ))
      _ = ∑ n ∈ R, ∑ m ∈ R, (if (m : ZMod p) = (n : ZMod p) then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
            have hiff : (p : ℤ) ∣ ((n : ℤ) - (m : ℤ)) ↔ (m : ZMod p) = (n : ZMod p) := by
              rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
              simp
            simp only [hiff]
  have hrange_eq : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have hp_pos : 0 < p := hp.pos
    omega
  have hzero_val : normSqR (trigPoly R (fun _ => 1) ((0 : ℝ) / (p : ℝ))) = (R.card : ℝ) ^ 2 := by
    have hpoly : trigPoly R (fun _ => 1) ((0 : ℝ) / (p : ℝ)) = (R.card : ℂ) := by
      simp [trigPoly]
    rw [hpoly]
    simp [normSqR]
  have hsplit :
      (R.card : ℝ) ^ 2 +
          ∑ a ∈ Finset.Ico 1 p, normSqR (trigPoly R (fun _ => 1) ((a : ℝ) / (p : ℝ))) =
        (p : ℝ) * ∑ r : ZMod p, (cnt r : ℝ) ^ 2 := by
    rw [← hparseval_mod, hrange_eq, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, hzero_val]
  let B : Finset (ZMod p) := Finset.univ \ A
  have hcnt_sum_all : ∑ r : ZMod p, cnt r = R.card := by
    simp only [cnt, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ n ∈ R, (∑ r : ZMod p, if (n : ZMod p) = r then 1 else 0) = 1 := by
      intro n _
      rw [Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl this]
    simp
  have hcnt_sum_B : ∑ r ∈ B, (cnt r : ℝ) = (R.card : ℝ) := by
    have hnat : ∑ r ∈ B, cnt r = ∑ r : ZMod p, cnt r := by
      refine Finset.sum_subset (Finset.subset_univ B) fun r _ hrB => ?_
      have hrA : r ∈ A := by
        simpa [B] using hrB
      simp only [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn hnr
      exact havoid n hn (hnr ▸ hrA)
    rw [← Nat.cast_sum, hnat, hcnt_sum_all]
  have hcs : (R.card : ℝ) ^ 2 ≤ (B.card : ℝ) * ∑ r ∈ B, (cnt r : ℝ) ^ 2 := by
    rw [← hcnt_sum_B]
    exact sq_sum_le_card_mul_sum_sq B (fun r => (cnt r : ℝ))
  have hSB_le : ∑ r ∈ B, (cnt r : ℝ) ^ 2 ≤ ∑ r : ZMod p, (cnt r : ℝ) ^ 2 := by
    exact Finset.sum_le_univ_sum_of_nonneg (fun r => sq_nonneg _)
  have hB_card : B.card = p - p / 2 := by
    rw [show B = Finset.univ \ A from rfl, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, ZMod.card, hA]
  have hp2 : 2 ≤ p := hp.two_le
  have hB_pos_nat : 0 < B.card := by omega
  have hB_ineq_nat : 3 * B.card ≤ 2 * p := by omega
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos_nat
  have hB_ineq : 3 * (B.card : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hB_ineq_nat
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hSB_nonneg : 0 ≤ ∑ r ∈ B, (cnt r : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmul_ineq :
      (B.card : ℝ) * (3 * (R.card : ℝ) ^ 2) ≤
        (B.card : ℝ) * (2 * (p : ℝ) * ∑ r ∈ B, (cnt r : ℝ) ^ 2) := by
    nlinarith
  have h3_le : 3 * (R.card : ℝ) ^ 2 ≤ 2 * (p : ℝ) * ∑ r ∈ B, (cnt r : ℝ) ^ 2 := by
    nlinarith
  nlinarith

private lemma hasDerivAt_trigPoly (R : Finset ℕ) (t : ℝ) :
    HasDerivAt (trigPoly R (fun _ => 1))
      (trigPoly R (fun n => 2 * Real.pi * Complex.I * (n : ℂ)) t) t := by
  unfold trigPoly
  have hterm : ∀ n ∈ R,
      HasDerivAt
        (fun x : ℝ => (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)))
        (2 * Real.pi * Complex.I * (n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) t := by
    intro n _
    set w : ℂ := 2 * Real.pi * Complex.I * (n : ℂ)
    have h1 : HasDerivAt (fun x : ℝ => w * (x : ℂ)) w t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w
      simpa using this
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (w * (x : ℂ)))
        (Complex.exp (w * (t : ℂ)) * w) t := h1.cexp
    simpa [mul_comm] using h2.const_mul (1 : ℂ)
  exact HasDerivAt.fun_sum hterm

private lemma hasDerivAt_normSqR_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x => normSqR (f x)) (2 * ((f t).re * f'.re + (f t).im * f'.im)) t := by
  have hre : HasDerivAt (fun x => (f x).re) f'.re t :=
    (Complex.reCLM.hasFDerivAt (x := f t)).comp_hasDerivAt t hf
  have him : HasDerivAt (fun x => (f x).im) f'.im t :=
    (Complex.imCLM.hasFDerivAt (x := f t)).comp_hasDerivAt t hf
  have hsum := (hre.mul hre).add (him.mul him)
  have heq_fn :
      (fun x => normSqR (f x)) = fun x => (f x).re * (f x).re + (f x).im * (f x).im := by
    funext x
    simp [normSqR, sq]
  have heq_val :
      2 * ((f t).re * f'.re + (f t).im * f'.im) =
        (f'.re * (f t).re + (f t).re * f'.re) + (f'.im * (f t).im + (f t).im * f'.im) := by
    ring
  rw [heq_fn, heq_val]
  exact hsum

private lemma integral_exp_int (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · set w : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hw : w ≠ 0 := by
      simp [w, Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => w⁻¹ * Complex.exp (w * (x : ℂ)))
          (Complex.exp (w * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => w * (x : ℂ)) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w
      have h2 := h1.cexp.const_mul w⁻¹
      have hval : w⁻¹ * (Complex.exp (w * (t : ℂ)) * w) = Complex.exp (w * (t : ℂ)) := by
        rw [mul_comm (Complex.exp _) w, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
      rw [← hval]
      exact h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (w * (t : ℂ)))
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ => Complex.exp (w * (t : ℂ)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hw1 : w * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      simp [w]
      ring
    rw [hw1, Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma integral_normSqR_trigPoly (R : Finset ℕ) (c : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, normSqR (trigPoly R c t)) = ∑ n ∈ R, normSqR (c n) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [trigPoly_mul_conj]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      (∑ n ∈ R, ∫ t in (0 : ℝ)..1, ∑ m ∈ R,
          c n * starRingEnd ℂ (c m) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)))
        = ∑ n ∈ R, ∑ m ∈ R,
            c n * starRingEnd ℂ (c m) *
              (∫ t in (0 : ℝ)..1,
                Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [intervalIntegral.integral_finsetSum]
            · refine Finset.sum_congr rfl fun m _ => ?_
              exact intervalIntegral.integral_const_mul _ _
            · intro m _
              exact (by fun_prop : Continuous _).intervalIntegrable 0 1
      _ = ∑ n ∈ R, ∑ m ∈ R,
            if m = n then c n * starRingEnd ℂ (c m) else 0 := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
            rw [integral_exp_int ((n : ℤ) - (m : ℤ))]
            have hiff : (n : ℤ) - (m : ℤ) = 0 ↔ m = n := by
              omega
            simp only [hiff]
            split_ifs <;> ring
      _ = ∑ n ∈ R, (normSqR (c n) : ℂ) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [Finset.sum_ite_eq' R n (fun m => c n * starRingEnd ℂ (c m))]
            simp [hn, mul_conj_eq_ofReal_normSqR]
      _ = ((∑ n ∈ R, normSqR (c n) : ℝ) : ℂ) := by
            push_cast
            rfl
  · intro n _
    exact (by fun_prop : Continuous _).intervalIntegrable 0 1

private lemma gallagher_local (f f' : ℝ → ℂ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (α r lam : ℝ) (hr : 0 < r) (hlam : 0 < lam) :
    normSqR (f α) ≤
      ∫ t in (α - r)..(α + r),
        (((2 * r)⁻¹ + lam) * normSqR (f t) + lam⁻¹ * normSqR (f' t)) := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  let g : ℝ → ℝ := fun t => normSqR (f t)
  let h : ℝ → ℝ := fun t => normSqR (f' t)
  let g' : ℝ → ℝ := fun t => 2 * ((f t).re * (f' t).re + (f t).im * (f' t).im)
  let B : ℝ → ℝ := fun t => lam * g t + lam⁻¹ * h t
  have hg_cont : Continuous g := continuous_normSqR_comp hf_cont
  have hh_cont : Continuous h := continuous_normSqR_comp hf'
  have hg'_cont : Continuous g' := by
    unfold g'
    fun_prop
  have hB_cont : Continuous B := by
    unfold B
    fun_prop
  have hB_nonneg : ∀ t, 0 ≤ B t := fun t =>
    add_nonneg (mul_nonneg hlam.le (normSqR_nonneg (f t)))
      (mul_nonneg (inv_nonneg.mpr hlam.le) (normSqR_nonneg (f' t)))
  have hg'_le : ∀ t, g' t ≤ B t := by
    intro t
    have hsq : 0 ≤ (lam * (f t).re - (f' t).re) ^ 2 + (lam * (f t).im - (f' t).im) ^ 2 := by
      positivity
    have hid : lam * (B t - g' t) =
        (lam * (f t).re - (f' t).re) ^ 2 + (lam * (f t).im - (f' t).im) ^ 2 := by
      dsimp [B, g, h, g', normSqR]
      field_simp [hlam.ne']
      ring
    nlinarith
  have hneg_g'_le : ∀ t, -g' t ≤ B t := by
    intro t
    have hsq : 0 ≤ (lam * (f t).re + (f' t).re) ^ 2 + (lam * (f t).im + (f' t).im) ^ 2 := by
      positivity
    have hid : lam * (B t + g' t) =
        (lam * (f t).re + (f' t).re) ^ 2 + (lam * (f t).im + (f' t).im) ^ 2 := by
      dsimp [B, g, h, g', normSqR]
      field_simp [hlam.ne']
      ring
    nlinarith
  set a : ℝ := α - r
  set b : ℝ := α + r
  have hab : a ≤ b := by linarith
  have hpt : ∀ x ∈ Set.Icc a b, g α ≤ g x + ∫ t in a..b, B t := by
    intro x hx
    rcases le_total x α with hxα | hαx
    · have hftc : ∫ t in x..α, g' t = g α - g x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hasDerivAt_normSqR_comp (hf t))
          (hg'_cont.intervalIntegrable x α)
      have hmono : ∫ t in x..α, g' t ≤ ∫ t in x..α, B t :=
        intervalIntegral.integral_mono_on hxα
          (hg'_cont.intervalIntegrable x α) (hB_cont.intervalIntegrable x α)
          (fun t _ => hg'_le t)
      have hsub : ∫ t in x..α, B t ≤ ∫ t in a..b, B t := by
        have h1 : (∫ t in a..x, B t) + (∫ t in x..α, B t) = ∫ t in a..α, B t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hB_cont.intervalIntegrable a x) (hB_cont.intervalIntegrable x α)
        have h2 : (∫ t in a..α, B t) + (∫ t in α..b, B t) = ∫ t in a..b, B t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hB_cont.intervalIntegrable a α) (hB_cont.intervalIntegrable α b)
        have hn1 : 0 ≤ ∫ t in a..x, B t :=
          intervalIntegral.integral_nonneg hx.1 (fun t _ => hB_nonneg t)
        have hn2 : 0 ≤ ∫ t in α..b, B t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => hB_nonneg t)
        linarith
      linarith
    · have hftc : ∫ t in α..x, g' t = g x - g α :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hasDerivAt_normSqR_comp (hf t))
          (hg'_cont.intervalIntegrable α x)
      have hftc_neg : ∫ t in α..x, (-g' t) = g α - g x := by
        rw [intervalIntegral.integral_neg, hftc]
        ring
      have hmono : ∫ t in α..x, (-g' t) ≤ ∫ t in α..x, B t :=
        intervalIntegral.integral_mono_on hαx
          (hg'_cont.neg.intervalIntegrable α x) (hB_cont.intervalIntegrable α x)
          (fun t _ => hneg_g'_le t)
      have hsub : ∫ t in α..x, B t ≤ ∫ t in a..b, B t := by
        have h1 : (∫ t in a..α, B t) + (∫ t in α..x, B t) = ∫ t in a..x, B t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hB_cont.intervalIntegrable a α) (hB_cont.intervalIntegrable α x)
        have h2 : (∫ t in a..x, B t) + (∫ t in x..b, B t) = ∫ t in a..b, B t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hB_cont.intervalIntegrable a x) (hB_cont.intervalIntegrable x b)
        have hn1 : 0 ≤ ∫ t in a..α, B t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => hB_nonneg t)
        have hn2 : 0 ≤ ∫ t in x..b, B t :=
          intervalIntegral.integral_nonneg hx.2 (fun t _ => hB_nonneg t)
        linarith
      linarith
  have hint_mono :
      (∫ _x in a..b, g α) ≤ ∫ x in a..b, (g x + ∫ t in a..b, B t) :=
    intervalIntegral.integral_mono_on hab
      intervalIntegrable_const
      ((hg_cont.add continuous_const).intervalIntegrable a b)
      hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hg_cont.intervalIntegrable a b) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hint_mono
  have hba : b - a = 2 * r := by dsimp [a, b]; ring
  rw [hba] at hint_mono
  have h2r_pos : 0 < 2 * r := by linarith
  have hdiv : g α ≤ (2 * r)⁻¹ * (∫ t in a..b, g t) + ∫ t in a..b, B t := by
    have := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr h2r_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ h2r_pos.ne', one_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ h2r_pos.ne', one_mul] at this
    exact this
  have hrhs :
      (2 * r)⁻¹ * (∫ t in a..b, g t) + ∫ t in a..b, B t =
        ∫ t in a..b, (((2 * r)⁻¹ + lam) * g t + lam⁻¹ * h t) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        ((hg_cont.const_mul (2 * r)⁻¹).intervalIntegrable a b)
        (hB_cont.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [B]
    ring
  rw [← hrhs]
  exact hdiv

private lemma sum_intervalIntegral_le (F : ℝ → ℝ)
    (hF_cont : Continuous F) (hF_nonneg : ∀ t, 0 ≤ F t)
    (r : ℝ) (S : Finset ℝ) :
    ∀ a b : ℝ, a ≤ b →
      (∀ c ∈ S, a ≤ c - r ∧ c + r ≤ b) →
      (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 2 * r ≤ |c₁ - c₂|) →
      ∑ c ∈ S, (∫ t in (c - r)..(c + r), F t) ≤ ∫ t in a..b, F t := by
  induction hn : S.card generalizing S with
  | zero =>
    intro a b hab _ _
    rw [Finset.card_eq_zero.mp hn, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg hab (fun t _ => hF_nonneg t)
  | succ n ih =>
    intro a b hab hbound hsep
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℝ := S.max' hne
    have hm : m ∈ S := Finset.max'_mem S hne
    let S' : Finset ℝ := S.erase m
    have hS'_card : S'.card = n := by
      rw [Finset.card_erase_of_mem hm, hn]
      simp
    have hm_bound := hbound m hm
    have hS'_bound : ∀ c ∈ S', a ≤ c - r ∧ c + r ≤ m - r := by
      intro c hc
      have hcS : c ∈ S := Finset.mem_of_mem_erase hc
      have hne_cm : c ≠ m := Finset.ne_of_mem_erase hc
      have hle_cm : c ≤ m := Finset.le_max' S c hcS
      have hsep_cm : 2 * r ≤ |m - c| := hsep m hm c hcS hne_cm.symm
      rw [abs_of_nonneg (sub_nonneg.mpr hle_cm)] at hsep_cm
      exact ⟨(hbound c hcS).1, by linarith⟩
    have hS'_sep : ∀ c₁ ∈ S', ∀ c₂ ∈ S', c₁ ≠ c₂ → 2 * r ≤ |c₁ - c₂| :=
      fun c₁ h₁ c₂ h₂ hne' =>
        hsep c₁ (Finset.mem_of_mem_erase h₁) c₂ (Finset.mem_of_mem_erase h₂) hne'
    have hih := ih S' hS'_card a (m - r) hm_bound.1 hS'_bound hS'_sep
    have htail : 0 ≤ ∫ t in (m + r)..b, F t :=
      intervalIntegral.integral_nonneg hm_bound.2 (fun t _ => hF_nonneg t)
    have hsplit1 :
        (∫ t in a..(m - r), F t) + (∫ t in (m - r)..(m + r), F t) =
          ∫ t in a..(m + r), F t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable a (m - r))
        (hF_cont.intervalIntegrable (m - r) (m + r))
    have hsplit2 :
        (∫ t in a..(m + r), F t) + (∫ t in (m + r)..b, F t) = ∫ t in a..b, F t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable a (m + r))
        (hF_cont.intervalIntegrable (m + r) b)
    rw [← Finset.add_sum_erase S (fun c => ∫ t in (c - r)..(c + r), F t) hm]
    linarith

private theorem large_sieve_bound {k : ℕ} (hk : 1000 ≤ k) (N Q : ℕ)
    (p : Fin k → ℕ) (A : (i : Fin k) → Finset (ZMod (p i))) (R : Finset ℕ)
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p)
    (hpQ : ∀ i, p i ≤ Q) (hQ2 : Q ^ 2 < N)
    (hA : ∀ i, (A i).card = (p i) / 2)
    (hR_le : ∀ n ∈ R, n ≤ N)
    (hR_avoid : ∀ i, ∀ n ∈ R, (n : ZMod (p i)) ∉ A i) :
    10 * R.card ≤ N := by
  by_cases hR0 : R.card = 0
  · simp [hR0]
  have hR_pos_nat : 0 < R.card := Nat.pos_of_ne_zero hR0
  have i0 : Fin k := ⟨0, by omega⟩
  have hQ_two : 2 ≤ Q := le_trans (hp i0).two_le (hpQ i0)
  have hN_gt_4 : 4 < N := by nlinarith
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  -- Step 1: Lower bound summed over all k ≥ 1000 primes
  let f : ℝ → ℂ := trigPoly R (fun _ => 1)
  have hlower_each : ∀ i : Fin k,
      (1 / 2 : ℝ) * (R.card : ℝ) ^ 2 ≤
        ∑ a ∈ Finset.Ico 1 (p i), normSqR (f ((a : ℝ) / (p i : ℝ))) := fun i =>
    lower_bound_per_prime R (p i) (hp i) (A i) (hA i) (hR_avoid i)
  have hlower :
      500 * (R.card : ℝ) ^ 2 ≤
        ∑ i : Fin k, ∑ a ∈ Finset.Ico 1 (p i), normSqR (f ((a : ℝ) / (p i : ℝ))) := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => hlower_each i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hk_real : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hR2_nonneg : 0 ≤ (R.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  -- Step 2: Farey points and separation
  let pts : Finset (Σ _ : Fin k, ℕ) :=
    (Finset.univ : Finset (Fin k)).sigma (fun i => Finset.Ico 1 (p i))
  let α : (Σ _ : Fin k, ℕ) → ℝ := fun x => (x.2 : ℝ) / (p x.1 : ℝ)
  let r : ℝ := 1 / (2 * (N : ℝ))
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hpts_bound : ∀ x ∈ pts, 0 ≤ α x - r ∧ α x + r ≤ 1 := by
    intro x hx
    simp only [pts, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ico] at hx
    have hpi_pos : (0 : ℝ) < (p x.1 : ℝ) := Nat.cast_pos.mpr (hp x.1).pos
    have hpi_le_N : p x.1 ≤ N := by
      have h1 : p x.1 ≤ Q := hpQ x.1
      have h2 : Q ≤ Q ^ 2 := Nat.le_self_pow (by norm_num) Q
      omega
    have hpi_le_2N : (p x.1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : p x.1 ≤ 2 * N := by omega
      exact_mod_cast this
    have h1_le_x : (1 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hx.1
    have hx_le_pm1 : (x.2 : ℝ) + 1 ≤ (p x.1 : ℝ) := by
      have : x.2 + 1 ≤ p x.1 := hx.2
      exact_mod_cast this
    constructor
    · dsimp [α, r]
      have hinv : 1 / (2 * (N : ℝ)) ≤ 1 / (p x.1 : ℝ) :=
        one_div_le_one_div_of_le hpi_pos hpi_le_2N
      have hfrac : 1 / (p x.1 : ℝ) ≤ (x.2 : ℝ) / (p x.1 : ℝ) :=
        div_le_div_of_nonneg_right h1_le_x hpi_pos.le
      linarith
    · dsimp [α, r]
      have hinv : 1 / (2 * (N : ℝ)) ≤ 1 / (p x.1 : ℝ) :=
        one_div_le_one_div_of_le hpi_pos hpi_le_2N
      have hsub : 1 - (x.2 : ℝ) / (p x.1 : ℝ) = ((p x.1 : ℝ) - (x.2 : ℝ)) / (p x.1 : ℝ) := by
        field_simp [hpi_pos.ne']
      have hfrac : 1 / (p x.1 : ℝ) ≤ ((p x.1 : ℝ) - (x.2 : ℝ)) / (p x.1 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hpi_pos.le
      linarith
  have hpts_sep : ∀ x ∈ pts, ∀ y ∈ pts, x ≠ y → 2 * r ≤ |α x - α y| := by
    intro x hx y hy hxy
    simp only [pts, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ico] at hx hy
    have hpx_pos : (0 : ℝ) < (p x.1 : ℝ) := Nat.cast_pos.mpr (hp x.1).pos
    have hpy_pos : (0 : ℝ) < (p y.1 : ℝ) := Nat.cast_pos.mpr (hp y.1).pos
    have hnum_ne : (x.2 : ℤ) * (p y.1 : ℤ) - (y.2 : ℤ) * (p x.1 : ℤ) ≠ 0 := by
      intro hzero
      have hnat : x.2 * p y.1 = y.2 * p x.1 := by omega
      by_cases hij : x.1 = y.1
      · have heq2 : x.2 = y.2 := by
          rw [hij] at hnat
          exact Nat.eq_of_mul_eq_mul_right (hp y.1).pos hnat
        exact hxy (Sigma.ext hij (heq_of_eq heq2))
      · have hp_ne : p x.1 ≠ p y.1 := hmono.injective.ne hij
        have hdvd : p x.1 ∣ x.2 * p y.1 := ⟨y.2, by linarith⟩
        rcases (hp x.1).dvd_mul.mp hdvd with hda | hdp
        · have hle : p x.1 ≤ x.2 := Nat.le_of_dvd (by omega) hda
          omega
        · have heq := ((hp y.1).dvd_iff_eq (hp x.1).ne_one).mp hdp
          exact hp_ne heq.symm
    have hnum_ge_one : (1 : ℝ) ≤ |(x.2 : ℝ) * (p y.1 : ℝ) - (y.2 : ℝ) * (p x.1 : ℝ)| := by
      have hint : (1 : ℤ) ≤ |(x.2 : ℤ) * (p y.1 : ℤ) - (y.2 : ℤ) * (p x.1 : ℤ)| :=
        Int.one_le_abs hnum_ne
      have hreal : (1 : ℝ) ≤ (|(x.2 : ℤ) * (p y.1 : ℤ) - (y.2 : ℤ) * (p x.1 : ℤ)| : ℝ) := by
        exact_mod_cast hint
      simpa [Int.cast_abs] using hreal
    have hprod_le_N : (p x.1 : ℝ) * (p y.1 : ℝ) ≤ (N : ℝ) := by
      have hnat : p x.1 * p y.1 ≤ N := by
        have h1 : p x.1 ≤ Q := hpQ x.1
        have h2 : p y.1 ≤ Q := hpQ y.1
        have h3 : p x.1 * p y.1 ≤ Q * Q := Nat.mul_le_mul h1 h2
        have h4 : Q * Q = Q ^ 2 := by ring
        omega
      exact_mod_cast hnat
    have hdiff : α x - α y =
        ((x.2 : ℝ) * (p y.1 : ℝ) - (y.2 : ℝ) * (p x.1 : ℝ)) / ((p x.1 : ℝ) * (p y.1 : ℝ)) := by
      dsimp [α]
      field_simp [hpx_pos.ne', hpy_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hpx_pos hpy_pos)]
    have h1 : 1 / (N : ℝ) ≤ 1 / ((p x.1 : ℝ) * (p y.1 : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hpx_pos hpy_pos) hprod_le_N
    have h2 : 1 / ((p x.1 : ℝ) * (p y.1 : ℝ)) ≤
        |(x.2 : ℝ) * (p y.1 : ℝ) - (y.2 : ℝ) * (p x.1 : ℝ)| / ((p x.1 : ℝ) * (p y.1 : ℝ)) :=
      div_le_div_of_nonneg_right hnum_ge_one (mul_pos hpx_pos hpy_pos).le
    have h2r : 2 * r = 1 / (N : ℝ) := by
      dsimp [r]
      field_simp [hN_pos.ne']
    linarith
  have hinj : Set.InjOn α (pts : Set (Σ _ : Fin k, ℕ)) := by
    intro x hx y hy heq
    by_contra hne
    have hsep := hpts_sep x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne
    rw [heq, sub_self, abs_zero] at hsep
    linarith
  -- Step 3: Gallagher local + global upper bound
  let lam : ℝ := 2 * Real.pi * (N : ℝ)
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    positivity
  let f' : ℝ → ℂ := trigPoly R (fun n => 2 * Real.pi * Complex.I * (n : ℂ))
  let F : ℝ → ℝ := fun t => ((2 * r)⁻¹ + lam) * normSqR (f t) + lam⁻¹ * normSqR (f' t)
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := hasDerivAt_trigPoly R
  have hf_cont : Continuous f := continuous_trigPoly R _
  have hf'_cont : Continuous f' := continuous_trigPoly R _
  have hF_cont : Continuous F := by
    dsimp [F]
    exact ((continuous_normSqR_comp hf_cont).const_mul _).add
      ((continuous_normSqR_comp hf'_cont).const_mul _)
  have hF_nonneg : ∀ t, 0 ≤ F t := fun t =>
    add_nonneg
      (mul_nonneg (add_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ 2 * r)) hlam_pos.le)
        (normSqR_nonneg (f t)))
      (mul_nonneg (inv_nonneg.mpr hlam_pos.le) (normSqR_nonneg (f' t)))
  have hsum_upper :
      (∑ i : Fin k, ∑ a ∈ Finset.Ico 1 (p i), normSqR (f ((a : ℝ) / (p i : ℝ)))) ≤
        ∫ t in (0 : ℝ)..1, F t := by
    calc
      (∑ i : Fin k, ∑ a ∈ Finset.Ico 1 (p i), normSqR (f ((a : ℝ) / (p i : ℝ))))
        = ∑ x ∈ pts, normSqR (f (α x)) := by
            rw [Finset.sum_sigma]
      _ = ∑ c ∈ pts.image α, normSqR (f c) := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ c ∈ pts.image α, ∫ t in (c - r)..(c + r), F t := by
            refine Finset.sum_le_sum fun c _ => ?_
            exact gallagher_local f f' hf_deriv hf'_cont c r lam hr_pos hlam_pos
      _ ≤ ∫ t in (0 : ℝ)..1, F t := by
            refine sum_intervalIntegral_le F hF_cont hF_nonneg r (pts.image α)
              0 1 zero_le_one ?_ ?_
            · intro c hc
              rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
              exact hpts_bound x hx
            · intro c₁ hc₁ c₂ hc₂ hne
              rcases Finset.mem_image.mp hc₁ with ⟨x, hx, rfl⟩
              rcases Finset.mem_image.mp hc₂ with ⟨y, hy, rfl⟩
              exact hpts_sep x hx y hy (fun h => hne (congr_arg α h))
  -- Step 4: Exact Parseval integral bound on [0, 1]
  have hint_f : (∫ t in (0 : ℝ)..1, normSqR (f t)) = (R.card : ℝ) := by
    rw [integral_normSqR_trigPoly]
    simp [normSqR]
  have hint_f' : (∫ t in (0 : ℝ)..1, normSqR (f' t)) ≤
      (R.card : ℝ) * (2 * Real.pi * (N : ℝ)) ^ 2 := by
    rw [integral_normSqR_trigPoly]
    calc
      (∑ n ∈ R, normSqR (2 * Real.pi * Complex.I * (n : ℂ)))
        = ∑ n ∈ R, (2 * Real.pi * (n : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            simp [normSqR]
      _ ≤ ∑ _n ∈ R, (2 * Real.pi * (N : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hR_le n hn
            have hnn : 0 ≤ 2 * Real.pi * (n : ℝ) :=
              mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (Nat.cast_nonneg n)
            have hle : 2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * (N : ℝ) := by
              have := Real.pi_pos
              nlinarith
            nlinarith
      _ = (R.card : ℝ) * (2 * Real.pi * (N : ℝ)) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hint_F : (∫ t in (0 : ℝ)..1, F t) ≤ (1 + 4 * Real.pi) * (N : ℝ) * (R.card : ℝ) := by
    have hsplit_F :
        (∫ t in (0 : ℝ)..1, F t) =
          ((2 * r)⁻¹ + lam) * (∫ t in (0 : ℝ)..1, normSqR (f t)) +
            lam⁻¹ * (∫ t in (0 : ℝ)..1, normSqR (f' t)) := by
      dsimp [F]
      rw [intervalIntegral.integral_add
            (((continuous_normSqR_comp hf_cont).const_mul _).intervalIntegrable 0 1)
            (((continuous_normSqR_comp hf'_cont).const_mul _).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit_F, hint_f]
    have h2r_inv : (2 * r)⁻¹ = (N : ℝ) := by
      dsimp [r]
      field_simp [hN_pos.ne']
    rw [h2r_inv]
    have hterm2 : lam⁻¹ * (∫ t in (0 : ℝ)..1, normSqR (f' t)) ≤
        lam⁻¹ * ((R.card : ℝ) * lam ^ 2) :=
      mul_le_mul_of_nonneg_left hint_f' (inv_nonneg.mpr hlam_pos.le)
    have hsimp : lam⁻¹ * ((R.card : ℝ) * lam ^ 2) = lam * (R.card : ℝ) := by
      field_simp [hlam_pos.ne']
    rw [hsimp] at hterm2
    have hcalc : ((N : ℝ) + lam) * (R.card : ℝ) + lam * (R.card : ℝ) =
        (1 + 4 * Real.pi) * (N : ℝ) * (R.card : ℝ) := by
      dsimp [lam]
      ring
    linarith
  -- Step 5: Combine lower and upper bounds
  have hcomb : 500 * (R.card : ℝ) ^ 2 ≤ (1 + 4 * Real.pi) * (N : ℝ) * (R.card : ℝ) :=
    le_trans hlower (le_trans hsum_upper hint_F)
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hR_pos_nat
  have h50 : (1 + 4 * Real.pi) * (N : ℝ) ≤ 50 * (N : ℝ) := by nlinarith
  have h500 : 500 * (R.card : ℝ) ^ 2 ≤ 50 * (N : ℝ) * (R.card : ℝ) :=
    le_trans hcomb (mul_le_mul_of_nonneg_right h50 hR_pos.le)
  have hfinal_real : 10 * (R.card : ℝ) ≤ (N : ℝ) := by nlinarith
  exact_mod_cast hfinal_real

end Green44LargeSieve

public theorem Green44LargeSieve.less_than_sqrt_proof :
    ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 2 < N →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N := by
  intro N p A remaining hp hmono hN hA
  exact Green44LargeSieve.large_sieve_bound le_rfl N (p 999) p A remaining hp hmono
    (fun i => hmono.monotone (Nat.le_of_lt_succ i.isLt)) hN hA
    (fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
    (fun i n hn => (Finset.mem_filter.mp hn).2 i)
