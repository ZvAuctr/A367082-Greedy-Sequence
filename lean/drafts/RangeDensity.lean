import EpochLocal
import Recurrence
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Consequences of odd-prime recurrence for the range on the positive integers. -/
namespace PrimeGreedy

open Filter
open scoped Topology

def OddChoicesRecur (p : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ N : ℕ, ∃ t ≥ N, p t = q

variable {a p : ℕ → ℕ}

/-- Every positive integer with an odd prime divisor belongs to the range. -/
theorem covered_of_odd_factor (g : IsRun a p) (hr : OddChoicesRecur p)
    {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hodd : Odd q) (hd : q ∣ m) :
    m ∈ Set.range a := by
  have h2 : q ≠ 2 := by obtain ⟨k, hk⟩ := hodd; omega
  exact PhaseFour.multiple_coverage g hm hd (hr q hq h2)

theorem omitted_is_power (g : IsRun a p) (hr : OddChoicesRecur p)
    {m : ℕ} (hm : 0 < m) (hmiss : m ∉ Set.range a) : ∃ e, m = 2^e := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd m with h | ⟨q,hq,hd,ho⟩
  · exact h
  · exact (hmiss (covered_of_odd_factor g hr hm hq ho hd)).elim

/-- If there is a positive omission, the positive omissions are exactly a tail
of powers of two. The seeds ensure the first missing exponent is at least two. -/
theorem omitted_tail (g : IsRun a p) (hr : OddChoicesRecur p)
    (h : ∃ m > 0, m ∉ Set.range a) :
    ∃ e₀ ≥ 2, ∀ m : ℕ, (0 < m ∧ m ∉ Set.range a) ↔ ∃ e ≥ e₀, m = 2^e := by
  classical
  obtain ⟨m, hm, hmiss⟩ := h
  obtain ⟨k,rfl⟩ := omitted_is_power g hr hm hmiss
  have hex : ∃ e : ℕ, (2:ℕ)^e ∉ Set.range a := ⟨k,hmiss⟩
  let e₀ := Nat.find hex
  have hfirst : (2:ℕ)^e₀ ∉ Set.range a := Nat.find_spec hex
  have hlarge : 2 ≤ e₀ := by
    by_contra! hs
    rcases (show e₀ = 0 ∨ e₀ = 1 by omega) with h0 | h1
    · exact hfirst ⟨0, by simpa [h0] using g.first⟩
    · exact hfirst ⟨1, by simpa [h1] using g.second⟩
  refine ⟨e₀, hlarge, fun m => ⟨?_, ?_⟩⟩
  · rintro ⟨hm, ho⟩
    obtain ⟨e, rfl⟩ := omitted_is_power g hr hm ho
    exact ⟨e,Nat.find_min' hex ho,rfl⟩
  · rintro ⟨e,he,rfl⟩
    refine ⟨by positivity, ?_⟩
    rcases he.eq_or_lt with rfl | hlt
    · exact hfirst
    · rintro ⟨i,hi⟩
      exact missing_power_tail g hlt (by omega) (fun j hj => hfirst ⟨j,hj⟩) i hi

/-- Count elements of the image among 1 through N, ignoring multiplicity. -/
noncomputable def rangeCount (a : ℕ → ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (· ∈ Set.range a)).card

private noncomputable def holes (a : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (· ∉ Set.range a)

private theorem split_count (N : ℕ) : rangeCount a N + (holes a N).card = N := by
  classical
  simpa [rangeCount,holes] using
    (Finset.Icc 1 N).card_filter_add_card_filter_not (· ∈ Set.range a)

theorem missed_count_le_log (g : IsRun a p) (hr : OddChoicesRecur p) (N : ℕ) :
    N - rangeCount a N ≤ Nat.log 2 N := by
  classical
  have hsub : holes a N ⊆ (Finset.Icc 1 (Nat.log 2 N)).image (fun e : ℕ => (2:ℕ)^e) := by
    intro m hm
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨hpos,hle⟩ := Finset.mem_Icc.mp hm
    obtain ⟨e,rfl⟩ := omitted_is_power g hr hpos hn
    have henz : 1 ≤ e := by
      by_contra! h
      exact hn ⟨0, by simpa [show e = 0 by omega] using g.first⟩
    exact Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr
      ⟨henz,Nat.le_log_of_pow_le (by decide) hle⟩,rfl⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsum := split_count (a := a) N
  simp at hcard
  omega

/-- Ordinary natural density, defined via the real proportion in [1,N]. -/
theorem range_density_of_odd_recurrence (g : IsRun a p) (hr : OddChoicesRecur p) :
    Tendsto (fun N : ℕ => (rangeCount a N : ℝ) / N) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.logb 2 N / N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmiss : Tendsto (fun N : ℕ => ((holes a N).card : ℝ) / N) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun N => ?_) hlog
    have hsum := split_count (a := a) N
    have h := missed_count_le_log g hr N
    have hc : (holes a N).card ≤ Nat.log 2 N := by omega
    exact div_le_div_of_nonneg_right
      ((show ((holes a N).card : ℝ) ≤ Nat.log 2 N by exact_mod_cast hc).trans
        (by simpa using Real.natLog_le_logb N 2)) (Nat.cast_nonneg _)
  apply (show Tendsto (fun N : ℕ => (1:ℝ) - ((holes a N).card : ℝ) / N) atTop (𝓝 1) by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hmiss).congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum : (rangeCount a N : ℝ) + (holes a N).card = N := by
    exact_mod_cast split_count (a := a) N
  field_simp
  linarith

#print axioms covered_of_odd_factor
#print axioms omitted_is_power
#print axioms omitted_tail
#print axioms missed_count_le_log
#print axioms range_density_of_odd_recurrence

end PrimeGreedy
