import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Lattice.Fold

/-! A367082 with the initial values 1, 2 from the OEIS example.
Index 0 in this file corresponds to position 1 in OEIS. -/

namespace PrimeGreedy

def Seen (a : ℕ → ℕ) (t m : ℕ) : Prop :=
  ∃ i ≤ t, a i = m

def Fresh (a : ℕ → ℕ) (t q : ℕ) : Prop :=
  ∀ i ≤ t, ¬ q ∣ a i

def Exclusive (u v p : ℕ) : Prop :=
  (p ∣ u ∧ ¬ p ∣ v) ∨ (p ∣ v ∧ ¬ p ∣ u)

def Choice (u v p : ℕ) : Prop :=
  p.Prime ∧
    ((Exclusive u v p ∧ ∀ r, r.Prime → Exclusive u v r → r ≤ p) ∨
     ((∀ r, r.Prime → ¬ Exclusive u v r) ∧ ¬ p ∣ u ∧ ¬ p ∣ v ∧
      ∀ r, r.Prime → ¬ r ∣ u → ¬ r ∣ v → p ≤ r))

structure IsRun (a p : ℕ → ℕ) : Prop where
  first : a 0 = 1
  second : a 1 = 2
  choice (t : ℕ) (ht : 1 ≤ t) : Choice (a (t - 1)) (a t) (p t)
  positive (t : ℕ) (ht : 1 ≤ t) : 0 < a (t + 1)
  divides (t : ℕ) (ht : 1 ≤ t) : p t ∣ a (t + 1)
  novel (t : ℕ) (ht : 1 ≤ t) : ¬ Seen a t (a (t + 1))
  minimum (t : ℕ) (ht : 1 ≤ t) (m : ℕ) :
    0 < m → p t ∣ m → ¬ Seen a t m → a (t + 1) ≤ m

variable {a p : ℕ → ℕ}

private theorem Choice.le_of_fresh {u v m q : ℕ} (h : Choice u v m) (hq : q.Prime)
    (hu : ¬ q ∣ u) (hv : ¬ q ∣ v)
    (hu' : ∀ r, r.Prime → r ∣ u → r ≤ q) (hv' : ∀ r, r.Prime → r ∣ v → r ≤ q) :
    m ≤ q := by
  rcases h with ⟨hm, hregular | hfallback⟩
  · rcases hregular.1 with hleft | hright
    · exact hu' m hm hleft.1
    · exact hv' m hm hright.1
  · exact hfallback.2.2.2 q hq hu hv

private theorem step_bounds (g : IsRun a p) {t q : ℕ} (ht : 1 ≤ t) (hq : q.Prime)
    (hf : Fresh a t q) (hl : ∀ i ≤ t, ∀ r, r.Prime → r ∣ a i → r < q) :
    p t ≤ q ∧ ∃ k, 0 < k ∧ k ≤ q ∧ a (t + 1) = p t * k := by
  have hch := g.choice t ht
  have hp := hch.1
  have hple := hch.le_of_fresh hq (hf _ (by omega)) (hf _ le_rfl)
    (fun r hr hd => (hl _ (by omega) r hr hd).le)
    (fun r hr hd => (hl t le_rfl r hr hd).le)
  have hmissing : ¬ Seen a t (p t * q) := by
    rintro ⟨i, hi, heq⟩
    apply hf i hi
    rw [heq]
    exact dvd_mul_left q (p t)
  have ha := g.minimum t ht (p t * q) (Nat.mul_pos hp.pos hq.pos)
    (dvd_mul_right (p t) q) hmissing
  obtain ⟨k, hk⟩ := g.divides t ht
  rw [hk] at ha
  have hkp : 0 < k := by
    by_contra h
    have hzero : k = 0 := by omega
    simpa [hk, hzero] using g.positive t ht
  exact ⟨hple, k, hkp, Nat.le_of_mul_le_mul_left ha hp.pos, hk⟩

private theorem factor_le_of_mul {r x y q : ℕ} (hr : r.Prime) (hd : r ∣ x * y)
    (hx : 0 < x) (hy : 0 < y) (hxq : x ≤ q) (hyq : y ≤ q) : r ≤ q := by
  rcases hr.dvd_mul.mp hd with hd | hd
  · exact (Nat.le_of_dvd hx hd).trans hxq
  · exact (Nat.le_of_dvd hy hd).trans hyq

/-- The first missing prime bounds every factor in the preceding prefix.
The square bound is sufficient to establish that the prefix must end. -/
theorem prefix_bounds (g : IsRun a p) {t q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hf : Fresh a t q) :
    ∀ i ≤ t, a i ≤ (q - 1) ^ 2 ∧ (∀ r, r.Prime → r ∣ a i → r < q) := by
  have hsq : 2 ≤ (q - 1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (show 2 ≤ q - 1 by omega) (show 1 ≤ q - 1 by omega)
  induction t with
  | zero =>
    intro i hi
    have he : i = 0 := by omega
    subst i
    rw [g.first]
    exact ⟨(by omega), fun r hr hd => (hr.ne_one (Nat.dvd_one.mp hd)).elim⟩
  | succ t ih =>
    have hprev := ih (fun i hi => hf i (by omega))
    intro i hi
    by_cases hi' : i ≤ t
    · exact hprev i hi'
    have he : i = t + 1 := by omega
    subst i
    by_cases ht : t = 0
    · subst t
      rw [g.second]
      refine ⟨hsq, ?_⟩
      intro r hr hd
      rw [(Nat.dvd_prime_two_le Nat.prime_two hr.two_le).1 hd]
      exact hq2
    have ht1 : 1 ≤ t := by omega
    obtain ⟨hple, k, hkpos, hkle, hk⟩ :=
      step_bounds g ht1 hq (fun j hj => hf j (by omega))
        (fun j hj => (hprev j hj).2)
    have hp := (g.choice t ht1).1
    have hno := hf (t + 1) le_rfl
    rw [hk] at hno
    have hplt : p t < q := by
      refine lt_of_le_of_ne hple ?_
      intro heq
      exact hno (heq ▸ dvd_mul_right (p t) k)
    have hklt : k < q := by
      refine lt_of_le_of_ne hkle ?_
      intro heq
      exact hno (heq ▸ dvd_mul_left k (p t))
    refine ⟨?_, ?_⟩
    · rw [hk, pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    · intro r hr hd
      rw [hk] at hd
      exact lt_of_le_of_ne (factor_le_of_mul hr hd hp.pos hkpos hple hkle)
        (fun heq => hno (heq ▸ hd))

private theorem term_is_prime_if_chosen (g : IsRun a p) {t q : ℕ} (ht : 1 ≤ t)
    (hq : q.Prime) (hchoice : p t = q) (hnovel : ¬ Seen a t q) :
    a (t + 1) = q := by
  have hdiv := g.divides t ht
  rw [hchoice] at hdiv
  exact le_antisymm (g.minimum t ht q hq.pos (hchoice ▸ dvd_refl (p t)) hnovel)
    (Nat.le_of_dvd (g.positive t ht) hdiv)

/-- The first term divisible by a new prime is either that prime, or the product
of that prime and the selected smaller prime. In the latter case the prime is next. -/
theorem first_divisor_forces_prime (g : IsRun a p) {t q : ℕ} (ht : 1 ≤ t)
    (hq : q.Prime) (hq2 : 2 < q) (hf : Fresh a t q) (hd : q ∣ a (t + 1)) :
    a (t + 1) = q ∨ (p t < q ∧ a (t + 1) = p t * q ∧ a (t + 2) = q) := by
  have hl i hi := (prefix_bounds g hq hq2 hf i hi).2
  obtain ⟨hple, k, hkpos, hkle, hk⟩ := step_bounds g ht hq hf hl
  have hqnovel : ¬ Seen a t q := by
    rintro ⟨i, hi, he⟩
    exact hf i hi (he ▸ dvd_refl (a i))
  by_cases he : p t = q
  · exact Or.inl (term_is_prime_if_chosen g ht hq he hqnovel)
  right
  have hplt := lt_of_le_of_ne hple he
  have hp := (g.choice t ht).1
  have hd' := hd
  rw [hk] at hd'
  have hkDvd := (hq.dvd_mul.mp hd').resolve_left
    (fun h => (not_le_of_gt hplt) (Nat.le_of_dvd hp.pos h))
  have hkEq := le_antisymm hkle (Nat.le_of_dvd hkpos hkDvd)
  rw [hkEq] at hk
  refine ⟨hplt, hk, ?_⟩
  have hqDiff : Exclusive (a t) (a (t + 1)) q := Or.inr ⟨hd, hf t le_rfl⟩
  have hn : 1 ≤ t + 1 := by omega
  have hch := g.choice (t + 1) hn
  rw [Nat.add_sub_cancel] at hch
  obtain ⟨hprime, hchg | hfall⟩ := hch
  · have hq_le := hchg.2 q hq hqDiff
    have h_le : p (t + 1) ≤ q := by
      rcases hchg.1 with hprev | hnew
      · exact (hl t le_rfl _ hprime hprev.1).le
      · have hdnew := hnew.1
        rw [hk] at hdnew
        exact factor_le_of_mul hprime hdnew hp.pos hq.pos hple le_rfl
    have hEq : p (t + 1) = q := le_antisymm h_le hq_le
    have hnovel : ¬ Seen a (t + 1) q := by
      rintro ⟨i, hi, hh⟩
      by_cases hi' : i ≤ t
      · exact hqnovel ⟨i, hi', hh⟩
      have heq : i = t + 1 := by omega
      subst i
      rw [hk] at hh
      have htwo := Nat.mul_le_mul_right q hp.two_le
      omega
    exact term_is_prime_if_chosen g hn hq hEq hnovel
  · exact (hfall.1 q hq hqDiff).elim

private theorem term_ne_of_lt (g : IsRun a p) {i j : ℕ} (hij : i < j) : a i ≠ a j := by
  intro heq
  by_cases hj : j = 1
  · subst j
    have hi : i = 0 := by omega
    subst i
    rw [g.first, g.second] at heq
    omega
  · have hn := g.novel (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hn
    exact hn ⟨i, by omega, heq⟩

private theorem term_injective (g : IsRun a p) : Function.Injective a := by
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (term_ne_of_lt g hij h).elim
  · rfl
  · exact (term_ne_of_lt g hji h.symm).elim

private theorem term_positive (g : IsRun a p) (i : ℕ) : 0 < a i := by
  cases i with
  | zero => simp [g.first]
  | succ i =>
    cases i with
    | zero => simp [g.second]
    | succ i => exact g.positive (i + 1) (by omega)

/-- By zero-based index (q - 1)^2 some term is divisible by q. -/
theorem divisor_appears_by (g : IsRun a p) {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    ∃ i ≤ (q - 1) ^ 2, q ∣ a i := by
  by_contra! hn
  let bound := (q - 1) ^ 2
  let indices := Finset.range (bound + 1)
  have hsmall : indices.image a ⊆ Finset.Icc 1 bound := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hie : i ≤ bound := by
      have := Finset.mem_range.mp hi
      omega
    exact Finset.mem_Icc.mpr
      ⟨term_positive g i, (prefix_bounds g hq hq2 hn i hie).1⟩
  have hcard := Finset.card_le_card hsmall
  rw [Finset.card_image_of_injOn (term_injective g).injOn] at hcard
  simp [indices] at hcard
  omega

/-- Each prime appears by the stated index and no larger prime factor
appears up through that term. The bound uses zero-based indexing. -/
theorem prime_appears_without_larger (g : IsRun a p) {q : ℕ} (hq : q.Prime) :
    ∃ n ≤ (q - 1) ^ 2 + 1, a n = q ∧
      ∀ i ≤ n, ∀ r, r.Prime → r ∣ a i → r ≤ q := by
  classical
  by_cases hqeq : q = 2
  · subst q
    refine ⟨1, by decide, g.second, ?_⟩
    intro i hi r hr hd
    have hz : i = 0 ∨ i = 1 := by omega
    rcases hz with rfl | rfl
    · rw [g.first] at hd
      exact (hr.ne_one (Nat.dvd_one.mp hd)).elim
    · rw [g.second] at hd
      exact Nat.le_of_dvd (by decide) hd
  have hq2 : 2 < q := by have := hq.two_le; omega
  obtain ⟨k, hkle, hk⟩ := divisor_appears_by g hq hq2
  have hex : ∃ i, q ∣ a i := ⟨k, hk⟩
  let m := Nat.find hex
  have hmdiv : q ∣ a m := Nat.find_spec hex
  have hmle : m ≤ (q - 1) ^ 2 := (Nat.find_min' hex hk).trans hkle
  have hm2 : 2 ≤ m := by
    by_contra h
    have hz : m = 0 ∨ m = 1 := by omega
    rcases hz with hz | hz
    · rw [hz, g.first] at hmdiv
      exact hq.ne_one (Nat.dvd_one.mp hmdiv)
    · rw [hz, g.second] at hmdiv
      exact (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) hmdiv)
  let t := m - 1
  have ht : 1 ≤ t := by omega
  have ht_eq : t + 1 = m := by omega
  have hf : Fresh a t q := by
    intro i hi
    exact Nat.find_min hex (show i < m by omega)
  have old i hi r hr hd := ((prefix_bounds g hq hq2 hf i hi).2 r hr hd).le
  have hd : q ∣ a (t + 1) := ht_eq ▸ hmdiv
  rcases first_divisor_forces_prime g ht hq hq2 hf hd with hnow | ⟨hplt, hprod, hnext⟩
  · refine ⟨t + 1, by omega, hnow, ?_⟩
    intro i hi r hr hdiv
    by_cases hlt : i ≤ t
    · exact old i hlt r hr hdiv
    have he : i = t + 1 := by omega
    rw [he, hnow] at hdiv
    exact Nat.le_of_dvd hq.pos hdiv
  · refine ⟨t + 2, by omega, hnext, ?_⟩
    intro i hi r hr hdiv
    by_cases hlt : i ≤ t
    · exact old i hlt r hr hdiv
    have he : i = t + 1 ∨ i = t + 2 := by omega
    rcases he with he | he
    · rw [he, hprod] at hdiv
      exact factor_le_of_mul hr hdiv (g.choice t ht).1.pos hq.pos hplt.le le_rfl
    · rw [he, hnext] at hdiv
      exact Nat.le_of_dvd hq.pos hdiv

/-- Any prime terms occur in increasing order. -/
theorem prime_terms_in_order (g : IsRun a p) {i j : ℕ}
    (hi : (a i).Prime) (hlt : a i < a j) (hj : (a j).Prime) : i < j := by
  obtain ⟨n, _, hn, hprefix⟩ := prime_appears_without_larger g hi
  have he : n = i := term_injective g hn
  subst n
  by_contra nh
  exact (not_le_of_gt hlt) (hprefix j (by omega) (a j) hj (dvd_refl (a j)))

/-- Full coverage is equivalent to every prime being chosen at arbitrarily late steps. -/
theorem coverage_iff_choice_unbounded (g : IsRun a p) :
    (∀ m : ℕ, 0 < m → ∃ i, a i = m) ↔
      ∀ q : ℕ, q.Prime → ∀ N : ℕ, ∃ t, N ≤ t ∧ p t = q := by
  constructor
  · intro hc q hq N
    let bound := (Finset.range (N + 2)).sup a
    have hlarge : bound < q ^ (bound + 1) :=
      (Nat.lt_succ_self bound).trans (Nat.lt_pow_self hq.one_lt)
    obtain ⟨i, hi⟩ := hc (q ^ (bound + 1)) (Nat.pow_pos hq.pos)
    have hiLarge : N + 1 < i := by
      by_contra! hn
      have ha : a i ≤ bound := Finset.le_sup (Finset.mem_range.mpr (by omega))
      rw [hi] at ha
      exact (not_le_of_gt hlarge) ha
    have ht : 1 ≤ i - 1 := by omega
    have hd := g.divides (i - 1) ht
    rw [show i - 1 + 1 = i by omega, hi] at hd
    have hp := (g.choice (i - 1) ht).1
    exact ⟨i - 1, by omega, (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)⟩
  · intro hr m hm
    by_cases hm1 : m = 1
    · exact ⟨0, g.first.trans hm1.symm⟩
    by_contra! hmissing
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    have hf : Set.Finite {i : ℕ | a i ≤ m} :=
      Set.Finite.preimage (term_injective g).injOn (Set.finite_le_nat m)
    obtain ⟨bound, hb⟩ := hf.bddAbove
    obtain ⟨t, ht, he⟩ := hr q hq (bound + 1)
    have ht' : 1 ≤ t := by omega
    have hd : p t ∣ m := by rwa [he]
    have hsmall := g.minimum t ht' m hm hd (fun ⟨i, _, hi⟩ => hmissing i hi)
    have hle : t + 1 ≤ bound := hb hsmall
    omega

/-- The two OEIS values 46 and 92 have the same set of prime divisors. -/
theorem no_exclusive_prime_46_92 {q : ℕ} (hq : q.Prime) : ¬ Exclusive 46 92 q := by
  have hiff : q ∣ 46 ↔ q ∣ 92 := by
    change q ∣ 46 ↔ q ∣ 46 * 2
    refine ⟨fun h => h.trans (dvd_mul_right 46 2), ?_⟩
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact h
    · rw [(Nat.dvd_prime_two_le Nat.prime_two hq.two_le).1 h]
      decide
  intro h
  rcases h with h | h
  · exact h.2 (hiff.mp h.1)
  · exact h.2 (hiff.mpr h.1)

theorem choice_after_46_92 {q : ℕ} (h : Choice 46 92 q) : q = 3 := by
  rcases h with ⟨hq, hregular | hfallback⟩
  · exact (no_exclusive_prime_46_92 hq hregular.1).elim
  · have hupper := hfallback.2.2.2 3 Nat.prime_three (by decide) (by decide)
    have hne : q ≠ 2 := by
      intro he
      subst q
      exact hfallback.2.1 (by decide)
    have := hq.two_le
    omega

#print axioms prefix_bounds
#print axioms first_divisor_forces_prime
#print axioms divisor_appears_by
#print axioms prime_appears_without_larger
#print axioms prime_terms_in_order
#print axioms coverage_iff_choice_unbounded
#print axioms no_exclusive_prime_46_92
#print axioms choice_after_46_92

end PrimeGreedy
