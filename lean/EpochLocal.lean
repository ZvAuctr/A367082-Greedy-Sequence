import PrimeGreedy
import Mathlib.Data.Nat.Factors

namespace PrimeGreedy

/-- With a fresh next prime R below 2q, a non-q choice producing a q-multiple
can only produce the product of its chosen prime and q. -/
theorem side_output_eq (g : IsRun a p) {t q R : ℕ} (ht : 1 ≤ t)
    (hq : q.Prime) (hR : R.Prime) (hf : Fresh a t R) (hRlt : R < 2*q)
    (hne : p t ≠ q) (hd : q ∣ a (t+1)) : a (t+1) = p t * q := by
  have hp := (g.choice t ht).1
  have hmiss : ¬ Seen a t (p t * R) := by
    rintro ⟨i, hi, he⟩
    exact hf i hi (he ▸ dvd_mul_left R (p t))
  have hbound := g.minimum t ht (p t * R) (Nat.mul_pos hp.pos hR.pos)
    (dvd_mul_right _ _) hmiss
  obtain ⟨k, hk⟩ := g.divides t ht
  rw [hk] at hbound hd ⊢
  have hkle := Nat.le_of_mul_le_mul_left hbound hp.pos
  have hkpos : 0 < k := by
    by_contra! hh
    have hz : k = 0 := by omega
    simpa [hk,hz] using g.positive t ht
  have hdiv := (hq.dvd_mul.mp hd).resolve_left
    (fun hd' => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd').symm)
  obtain ⟨k',he⟩ := hdiv
  have hk' : k' = 1 := by
    by_contra hh
    by_cases hz : k' = 0
    · simp [he,hz] at hkpos
    · have h2 : 2 ≤ k' := by omega
      have h := Nat.mul_le_mul_left q h2
      omega
  simp [he,hk']

/-- Comparing q*k with q*p exposes p if all factors of k are smaller. -/
theorem choice_of_common_multiplier {q k p s : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hne : p ≠ q) (hk : ¬ p ∣ k)
    (hsmall : ∀ r, r.Prime → r ∣ k → r ≤ p)
    (hc : Choice (q*k) (q*p) s) : s = p := by
  have hnq : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hdiff : Exclusive (q*k) (q*p) p :=
    Or.inr ⟨dvd_mul_left _ _, fun h => (hp.dvd_mul.mp h).elim hnq hk⟩
  obtain ⟨hs, h | h⟩ := hc
  · apply le_antisymm _ (h.2 p hp hdiff)
    rcases h.1 with hleft | hright
    · rcases hs.dvd_mul.mp hleft.1 with hd | hd
      · exact (hleft.2 (hd.trans (dvd_mul_right _ _))).elim
      · exact hsmall s hs hd
    · rcases hs.dvd_mul.mp hright.1 with hd | hd
      · exact (hright.2 (hd.trans (dvd_mul_right _ _))).elim
      · exact Nat.le_of_dvd hp.pos hd
  · exact (h.1 p hp hdiff).elim

theorem choice_swap {u v s : ℕ} (hc : Choice u v s) : Choice v u s := by
  have swap {x y r : ℕ} (h : Exclusive x y r) : Exclusive y x r := h.symm
  obtain ⟨hp, h | h⟩ := hc
  · exact ⟨hp, Or.inl ⟨swap h.1, fun r hr hd => h.2 r hr (swap hd)⟩⟩
  · exact ⟨hp, Or.inr ⟨fun r hr hd => h.1 r hr (swap hd), h.2.2.1, h.2.1,
      fun r hr hv hu => h.2.2.2 r hr hu hv⟩⟩

/-- The following-multiple branch in the odd-prime forcing argument. -/
theorem choice_of_successor_pair {q p s : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hne : p ≠ q) (odd : Odd p) (hc : Choice (q*p) (q*(p+1)) s) : s = p := by
  apply choice_of_common_multiplier hq hp hne _ _ (choice_swap hc)
  · intro hd
    have h := Nat.dvd_sub hd (dvd_refl p)
    simp at h
    exact hp.ne_one h
  · intro r hr hd
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
    have hnp : ¬ (p+1).Prime := by
      intro hprime
      obtain ⟨x,hx⟩ := odd
      have htwo : 2 ∣ p+1 := ⟨x+1, by omega⟩
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp htwo
      have := hp.two_le
      omega
    by_contra! hh
    have he : r = p + 1 := by omega
    rw [he] at hr
    exact hnp hr

/-- A square/neighbor event exposes 2. This direction only needs d>0;
adjacency and the power being next to q concern the converse. -/
theorem choice_of_square_and_power {q d s : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hd : 0 < d) (hc : Choice (q*q) (q*2^d) s) : s = 2 := by
  have hn : ¬ 2 ∣ q := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have hex : Exclusive (q*q) (q*2^d) 2 := Or.inr
    ⟨(dvd_pow_self 2 (by omega : d ≠ 0)).trans (dvd_mul_left _ _),
     fun h => (Nat.prime_two.dvd_mul.mp h).elim hn hn⟩
  obtain ⟨hs,h | h⟩ := hc
  · rcases h.1 with hl | hr
    · have hsq := hs.dvd_mul.mp hl.1
      exact (hl.2 ((hsq.elim id id).trans (dvd_mul_right _ _))).elim
    · rcases hs.dvd_mul.mp hr.1 with hq' | hp
      · exact (hr.2 (hq'.trans (dvd_mul_right _ _))).elim
      · exact (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow hp)
  · exact (h.1 2 Nat.prime_two hex).elim

/-- An omitted positive power of 2 excludes every greater power. -/
theorem missing_power_tail (g : IsRun a p) {e f : ℕ} (hef : e < f) (he : 0 < e)
    (hm : ∀ i, a i ≠ 2^e) : ∀ i, a i ≠ 2^f := by
  intro i hi
  have hlt : (2:ℕ)^e < 2^f := Nat.pow_lt_pow_right (by decide) hef
  have hlo : 2 ≤ (2:ℕ)^e := by
    calc
      2 = (2:ℕ)^1 := by decide
      _ ≤ 2^e := Nat.pow_le_pow_right (by decide) he
  have hi2 : 2 ≤ i := by
    by_contra! hl
    have hh : i = 0 ∨ i = 1 := by omega
    rcases hh with rfl | rfl
    · rw [g.first] at hi
      omega
    · rw [g.second] at hi
      omega
  have ht : 1 ≤ i-1 := by omega
  have hi' : i-1+1=i := by omega
  have hdiv := g.divides (i-1) ht
  rw [hi',hi] at hdiv
  have hp := (g.choice (i-1) ht).1
  have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv)
  have hm' : ¬ Seen a (i-1) (2^e) := fun ⟨j,_,hj⟩ => hm j hj
  have hsmall := g.minimum (i-1) ht (2^e) (Nat.pow_pos (by decide))
    (by rw [hp2]; exact dvd_pow_self 2 (by omega : e ≠ 0)) hm'
  rw [hi',hi] at hsmall
  omega

/-- Interface between the paper's odd-prime theorem and the earlier Lean
coverage equivalence. Its odd recurrence hypothesis is explicit. -/
theorem coverage_iff_two_given_odd (g : IsRun a p)
    (ho : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ N : ℕ, ∃ t, N ≤ t ∧ p t = q) :
    (∀ m : ℕ, 0 < m → ∃ i, a i = m) ↔ (∀ N : ℕ, ∃ t, N ≤ t ∧ p t = 2) := by
  rw [coverage_iff_choice_unbounded g]
  constructor
  · intro h
    exact h 2 Nat.prime_two
  · intro h q hq
    by_cases heq : q = 2
    · simpa [heq] using h
    · exact ho q hq heq

/-- Arithmetic converse for coprime regular multipliers. In the application
they are consecutive, the odd multiplier is x and the even multiplier is y. -/
theorem exceptional_cofactors {q x y : ℕ} (hq : q.Prime) (hx : 1 < x)
    (hy : 0 < y) (hodd : ¬ 2 ∣ x) (heven : 2 ∣ y) (hcop : x.Coprime y)
    (hbound : x < 2*q) (hc : Choice (q*x) (q*y) 2) :
    x = q ∧ ∃ d > 0, y = 2^d := by
  obtain ⟨_, hr | hf⟩ := hc
  · have exposed {r : ℕ} (hp : r.Prime) (hne : r ≠ q) (hd : r ∣ x ∨ r ∣ y) : r = 2 := by
      have hnq : ¬ r ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
      have hex : Exclusive (q*x) (q*y) r := by
        rcases hd with hd | hd
        · refine Or.inl ⟨hd.trans (dvd_mul_left _ _), fun h => ?_⟩
          exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hd ((hp.dvd_mul.mp h).resolve_left hnq))
        · refine Or.inr ⟨hd.trans (dvd_mul_left _ _), fun h => ?_⟩
          exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop ((hp.dvd_mul.mp h).resolve_left hnq) hd)
      exact le_antisymm (hr.2 r hp hex) hp.two_le
    obtain ⟨r, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    have hequal : r = q := by
      by_contra hn
      have hh := exposed hp hn (Or.inl hd)
      rw [hh] at hd
      exact hodd hd
    rw [hequal] at hd
    obtain ⟨k,hk⟩ := hd
    have hk1 : k = 1 := by
      by_contra hn
      by_cases hz : k = 0
      · simp [hk,hz] at hx
      · have h2 : 2 ≤ k := by omega
        have h := Nat.mul_le_mul_left q h2
        omega
    have hxq : x = q := by simpa [hk1] using hk
    have hqy : ¬ q ∣ y := by
      intro h
      apply hq.ne_one
      exact Nat.eq_one_of_dvd_coprimes hcop (hxq ▸ dvd_refl q) h
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) (Nat.ne_of_gt hy)
      (fun {s} hs hsy => exposed hs (fun he => hqy (he ▸ hsy)) (Or.inr hsy))
    refine ⟨hxq, _, ?_, hpow⟩
    by_contra! hn
    have hz : y.primeFactorsList.length = 0 := by omega
    rw [hz, pow_zero] at hpow
    rw [hpow] at heven
    exact (by decide : ¬ 2 ∣ 1) heven
  · exact (hf.2.2.1 (heven.trans (dvd_mul_left _ _))).elim

#print axioms exceptional_cofactors
#print axioms choice_of_square_and_power
#print axioms missing_power_tail
#print axioms coverage_iff_two_given_odd
#print axioms side_output_eq
#print axioms choice_of_common_multiplier
#print axioms choice_swap
#print axioms choice_of_successor_pair

end PrimeGreedy
