import EpochLocal
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.IntervalCases

namespace PrimeGreedy.Epoch
open Nat

/-- First divisible output, indexed from zero. This can precede the prime itself. -/
noncomputable def birth {a p : ℕ → ℕ} (g : IsRun a p) {q : ℕ} (hq : q.Prime) : ℕ :=
  Nat.find (show ∃ i, q ∣ a i from by
    obtain ⟨i, _, hi, _⟩ := prime_appears_without_larger g hq
    exact ⟨i, hi ▸ dvd_refl q⟩)

variable {a p : ℕ → ℕ} (g : IsRun a p) {q R : ℕ}

theorem divides_birth (hq : q.Prime) : q ∣ a (birth g hq) := Nat.find_spec _

theorem fresh_iff_before (hq : q.Prime) (i : ℕ) : Fresh a i q ↔ i < birth g hq := by
  constructor
  · intro h
    by_contra! hn
    exact h _ hn (divides_birth g hq)
  · intro h j hj
    exact Nat.find_min _ (show j < birth g hq by omega)

theorem birth_strict (hq : q.Prime) (hR : R.Prime) (hlt : q < R) :
    birth g hq < birth g hR := by
  obtain ⟨i, _, hi, hfac⟩ := prime_appears_without_larger g hq
  have hqle : birth g hq ≤ i := Nat.find_min' _ (hi ▸ dvd_refl q)
  have hRi : i < birth g hR := (fresh_iff_before g hR i).1
    (fun j hj hd => (not_le_of_gt hlt) (hfac _ hj R hR hd))
  omega

/-- Explicit strict bound throughout the range used in the paper. -/
theorem square_lt_primorial {n : ℕ} (hn : 10 ≤ n) : n^2 < primorial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 20
    · interval_cases n <;> decide
    let k := n / 2
    have hk : 10 ≤ k := by dsimp [k]; omega
    have hkn : k < n := by dsimp [k]; omega
    have hprev := ih k hkn hk
    obtain ⟨r, hr, hrk, hrle⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
    have hrn : r ≤ n := by dsimp [k] at hrle; omega
    have hc : r.Coprime (primorial k) := hr.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt hrk) (hr.dvd_primorial_iff.mp hd))
    have hd := hc.mul_dvd_of_dvd_of_dvd (hr.dvd_primorial_iff.mpr hrn)
      (primorial_dvd_primorial hkn.le)
    have hle := Nat.le_of_dvd (primorial_pos n) hd
    have hten : 10 * k^2 ≤ r * primorial k := Nat.mul_le_mul (by omega) hprev.le
    have hsquare : n^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left (by dsimp [k]; omega) _
    nlinarith [show 100 ≤ k*k from Nat.mul_le_mul hk hk]

private theorem pos_at (i : ℕ) : 0 < a i := by
  rcases i with _ | (_ | i)
  · simp [g.first]
  · simp [g.second]
  · exact g.positive (i+1) (by omega)

/-- A fresh prime at least 11 cannot itself be selected. Fallback would
require a positive prefix term divisible by the primorial, above its square bound. -/
theorem cannot_choose_fresh {t : ℕ} (ht : 1 ≤ t) (hq : q.Prime)
    (hq11 : 11 ≤ q) (hf : Fresh a t q) : p t ≠ q := by
  intro he
  obtain ⟨_, h | h⟩ := he ▸ g.choice t ht
  · exact h.1.elim (fun h => hf _ (by omega) h.1) (fun h => hf _ le_rfl h.1)
  · have hall : ∀ r, r.Prime → r < q → r ∣ a t := by
      intro r hr hrq
      by_contra hn
      have hn' : ¬ r ∣ a (t-1) := fun hd => h.1 r hr (Or.inl ⟨hd,hn⟩)
      exact (not_le_of_gt hrq) (h.2.2.2 r hr hn' hn)
    have hsub : Nat.primesLE (q-1) ⊆ (a t).primeFactors := by
      intro r hr
      obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hr
      exact Nat.mem_primeFactors.mpr ⟨h2, hall _ h2 (by omega), (pos_at g t).ne'⟩
    have hd : primorial (q-1) ∣ a t := by
      rw [primorial_eq_prod_primesLE]
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (a t).prod_primeFactors_dvd
    have hle := Nat.le_of_dvd (pos_at g t) hd
    have hbound := (prefix_bounds g hq (by omega) hf t le_rfl).1
    have hgt := square_lt_primorial (n := q-1) (by omega)
    omega

theorem product_birth (hq : q.Prime) (hlarge : 11 ≤ q) :
    ∃ t, 1 ≤ t ∧ birth g hq = t+1 ∧ p t < q ∧
      a (t+1) = p t * q ∧ a (t+2) = q := by
  let b := birth g hq
  have hd : q ∣ a b := divides_birth g hq
  have hb : 2 ≤ b := by
    by_contra! hs
    have hh : b = 0 ∨ b = 1 := by omega
    rcases hh with hh | hh
    · rw [hh, g.first] at hd
      exact hq.ne_one (Nat.dvd_one.mp hd)
    · rw [hh, g.second] at hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
  let t := b-1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have he : t+1=b := by dsimp [t]; omega
  have hf := (fresh_iff_before g hq t).2 (by change t < b; omega)
  have hprod := first_divisor_forces_prime g ht hq (by omega) hf (he ▸ hd)
  refine ⟨t, ht, he.symm, ?_⟩
  rcases hprod with prime | prod
  · have hd' := g.divides t ht
    rw [prime] at hd'
    exact ((cannot_choose_fresh g ht hq hlarge hf)
      ((Nat.prime_dvd_prime_iff_eq (g.choice t ht).1 hq).mp hd')).elim
  · exact prod

/-- Minimality of product birth pre-fills all smaller multiples of its selected prime. -/
theorem birth_linear_bound (hq : q.Prime) (hq11 : 11 ≤ q) : q-1 ≤ birth g hq := by
  obtain ⟨t,ht,he,_,hprod,_⟩ := product_birth g hq hq11
  have hp := (g.choice t ht).1.pos
  let slots := Finset.Ico 1 q
  have hsubset : slots.image (fun k => p t*k) ⊆ (Finset.range (t+1)).image a := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hkpos,hklt⟩ := Finset.mem_Ico.mp hk
    by_contra hn
    have hmiss : ¬ Seen a t (p t*k) := by
      rintro ⟨i,hi,hi'⟩
      exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hi'⟩)
    have hmin := g.minimum t ht (p t*k) (Nat.mul_pos hp hkpos) (dvd_mul_right _ _) hmiss
    rw [hprod] at hmin
    exact (not_le_of_gt hklt) (Nat.le_of_mul_le_mul_left hmin hp)
  have hcard := (Finset.card_le_card hsubset).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_left hp hxy)] at hcard
  simpa [slots,he] using hcard

/-- Consecutive primes, with the successor specified by its universal property. -/
def Consecutive (q R : ℕ) : Prop :=
  q.Prime ∧ R.Prime ∧ q < R ∧ ∀ r, r.Prime → q < r → R ≤ r

theorem next_lt_double (h : Consecutive q R) (hq2 : 2 < q) : R < 2*q := by
  obtain ⟨r,hr,hrq,hrle⟩ := Nat.exists_prime_lt_and_le_two_mul q h.1.ne_zero
  have hle := (h.2.2.2 r hr hrq).trans hrle
  have hne : R ≠ 2*q := by
    intro e
    have hd : 2 ∣ R := e ▸ dvd_mul_right 2 q
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h.2.1).mp hd
    have hh := h.2.2.1
    omega
  omega

theorem prime_factor_le {t i r : ℕ} (h : Consecutive q R)
    (ht : t < birth g h.2.1) (hi : i ≤ t) (hr : r.Prime) (hd : r ∣ a i) : r ≤ q := by
  have hbig := (prefix_bounds g h.2.1 (lt_of_le_of_lt h.1.two_le h.2.2.1)
    ((fresh_iff_before g h.2.1 t).2 ht) i hi).2 r hr hd
  by_contra! hn
  exact (not_le_of_gt hbig) (h.2.2.2 r hr hn)

theorem mixed_selects {i : ℕ} (h : Consecutive q R) (hi : i+1 < birth g h.2.1)
    (hex : Exclusive (a i) (a (i+1)) q) : p (i+1) = q := by
  have hc := g.choice (i+1) (by omega)
  rw [Nat.add_sub_cancel] at hc
  obtain ⟨hp,hc | hc⟩ := hc
  · refine le_antisymm ?_ (hc.2 q h.1 hex)
    rcases hc.1 with hh | hh
    · exact prime_factor_le g h hi (by omega) hp hh.1
    · exact prime_factor_le g h hi le_rfl hp hh.1
  · exact (hc.1 q h.1 hex).elim

/-- No adjacent q-free pair from the first q multiple through the last q-epoch output. -/
theorem no_double_miss (h : Consecutive q R) {i : ℕ}
    (hlo : birth g h.1 ≤ i) (hhi : i < birth g h.2.1) : q ∣ a i ∨ q ∣ a (i+1) := by
  induction i, hlo using Nat.le_induction with
  | base => exact Or.inl (divides_birth g h.1)
  | succ i _ ih =>
    by_cases hd : q ∣ a (i+1)
    · exact Or.inl hd
    · have hprev := (ih (by omega)).resolve_right hd
      have he := mixed_selects g h hhi (Or.inl ⟨hprev,hd⟩)
      exact Or.inr (he ▸ g.divides (i+1) (by omega))

/-- Side outputs in the actual prime epoch, including its left endpoint. -/
theorem side_in_epoch (h : Consecutive q R) (hq2 : 2 < q) {t : ℕ}
    (ht : 1 ≤ t) (hi : t < birth g h.2.1) (hne : p t ≠ q) (hd : q ∣ a (t+1)) :
    a (t+1) = p t * q :=
  side_output_eq g ht h.1 h.2.1 ((fresh_iff_before g h.2.1 t).2 hi)
    (next_lt_double h hq2) hne hd

#print axioms birth_linear_bound
#print axioms next_lt_double
#print axioms prime_factor_le
#print axioms mixed_selects
#print axioms no_double_miss
#print axioms side_in_epoch
#print axioms divides_birth
#print axioms fresh_iff_before
#print axioms birth_strict
#print axioms square_lt_primorial
#print axioms cannot_choose_fresh
#print axioms product_birth
end PrimeGreedy.Epoch
