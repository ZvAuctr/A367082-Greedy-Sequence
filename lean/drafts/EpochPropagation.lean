import Init

/-!
Tail argument for A367082. This lemma isolates exactly the interface
to the unproved single-epoch side-choice classification. All indices here
are zero-based. The sequence of epoch starts may omit finitely many initial
epochs. A choice at time t uses a t as its later input.
-/

namespace EpochPropagation

/-- A growing sequence of epoch starts covers its tail. -/
theorem locate (b : Nat → Nat) (step : ∀ n, b n < b (n+1)) {N i : Nat}
    (hi : b N ≤ i) : ∃ n, N ≤ n ∧ b n ≤ i ∧ i < b (n+1) := by
  suffices aux : ∀ d n, b n ≤ i → i-b n = d → ∃ k, n ≤ k ∧ b k ≤ i ∧ i < b (k+1) from
    aux (i - b N) N hi rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro n hn he
    by_cases h : i < b (n+1)
    · exact ⟨n,Nat.le_refl _,hn,h⟩
    · have hs := step n
      obtain ⟨k,h1,h2,h3⟩ := ih (i - b (n+1)) (by omega) (n+1) (by omega) rfl
      exact ⟨k,by omega,h2,h3⟩

/-- Assume the two local trigger-free transmission rules:
a non-two birth prevents both a two choice and a two birth in the next
epoch; consecutive two births force an epoch of length two.
The existence of arbitrarily late choices of two and arbitrarily late
multiples of eight then forces unboundedly many successful epochs. -/
theorem unbounded_events_of_local_rules
    (a p b q : Nat → Nat) (bornTwo event : Nat → Prop)
    (growth : ∀ n, b n < b (n+1)) (odd : ∀ n, q n % 2 = 1)
    (birthTerms : ∀ n, bornTwo n → a (b n) = 2*q n ∧ a (b n+1) = q n)
    (noChoice : ∀ n, ¬ event n → ¬ bornTwo n →
      (∀ t, b n ≤ t → t < b (n+1) → p t ≠ 2) ∧ ¬ bornTwo (n+1))
    (short : ∀ n, ¬ event n → bornTwo n → bornTwo (n+1) → b (n+1) = b n + 2)
    (two : ∀ T, ∃ t, T ≤ t ∧ p t = 2)
    (eight : ∀ T, ∃ i, T ≤ i ∧ 8 ∣ a i) :
    ∀ N, ∃ n, N ≤ n ∧ event n := by
  intro N
  apply Classical.byContradiction
  intro hfail
  have noEvent (n) (hn : N ≤ n) : ¬ event n := fun he => hfail ⟨n,hn,he⟩
  have allBorn (n) (hn : N ≤ n) : bornTwo n := by
    apply Classical.byContradiction
    intro hnb
    have propagate (m) (hm : n ≤ m) : ¬ bornTwo m := by
      induction m,hm using Nat.le_induction with
      | base => exact hnb
      | succ m hm ih => exact (noChoice m (noEvent m (by omega)) ih).2
    obtain ⟨t,ht,hp⟩ := two (b n)
    obtain ⟨k,hk,hlo,hhi⟩ := locate b growth ht
    exact (noChoice k (noEvent k (by omega)) (propagate k hk)).1 t hlo hhi hp
  obtain ⟨i,hi,hd⟩ := eight (b N)
  obtain ⟨n,hn,hlo,hhi⟩ := locate b growth hi
  have hlen := short n (noEvent n hn) (allBorn n hn) (allBorn (n+1) (by omega))
  have hodd := odd n
  obtain ⟨hfirst,hsecond⟩ := birthTerms n (allBorn n hn)
  rcases (show i = b n ∨ i = b n + 1 by omega) with h | h
  · rw [h,hfirst] at hd
    omega
  · rw [h,hsecond] at hd
    omega

#print axioms locate
#print axioms unbounded_events_of_local_rules
end EpochPropagation
