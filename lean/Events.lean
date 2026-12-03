import EpochLocal
import Mathlib.NumberTheory.Fermat

namespace PhaseFour
open PrimeGreedy

/-- Zero-based adjacent terms. Dropping the epoch restriction only strengthens
the forward implication from triggers to recurrent choices. -/
def Trigger (a : ℕ → ℕ) (q : ℕ) : Prop :=
  q.Prime ∧ 11 ≤ q ∧ ∃ i d : ℕ, 0 < d ∧
    (q + 1 = 2^d ∨ 2^d + 1 = q) ∧
    ((a i = q*q ∧ a (i+1) = q*2^d) ∨ (a i = q*2^d ∧ a (i+1) = q*q))

theorem triggers_force_recurrence (g : IsRun a p)
    (hu : ∀ B, ∃ q > B, Trigger a q) : ∀ N, ∃ t ≥ N, p t = 2 := by
  intro N
  let b := (Finset.range (N+2)).sup a
  obtain ⟨q,hqb,hq,hl,i,d,hd,_,hp⟩ := hu b
  have hc := g.choice (i+1) (by omega)
  rw [Nat.add_sub_cancel] at hc
  have hq2 : q ≠ 2 := by omega
  have hsq : q ≤ q*q := by
    simpa using Nat.mul_le_mul_left q hq.one_le
  have hbound : ∀ j ≤ N+1, a j ≤ b :=
    fun j hj => Finset.le_sup (Finset.mem_range.mpr (by omega))
  rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2] at hc
    refine ⟨i+1,?_,choice_of_square_and_power hq hq2 hd hc⟩
    by_contra! h
    have := hbound i (by omega)
    omega
  · rw [h1,h2] at hc
    refine ⟨i+1,?_,choice_of_square_and_power hq hq2 hd (choice_swap hc)⟩
    by_contra! h
    have := hbound (i+1) (by omega)
    omega

def Special (q : ℕ) : Prop :=
  q.Prime ∧ ((∃ d : ℕ, d.Prime ∧ q = 2^d-1) ∨ (∃ k : ℕ, q = 2^(2^k)+1))

theorem special_of_trigger (event : Trigger a q) : Special q := by
  obtain ⟨hq,hl,_,d,hd,hs,_⟩ := event
  refine ⟨hq,?_⟩
  rcases hs with h | h
  · have he : q = 2^d-1 := by omega
    have hn : d ≠ 1 := by rintro rfl; simp at h; omega
    exact Or.inl ⟨d,(Nat.prime_of_pow_sub_one_prime hn (he ▸ hq)).2,he⟩
  · have he := Nat.pow_of_pow_add_prime (a := 2) (by decide) hd.ne' (h.symm ▸ hq)
    obtain ⟨k,rfl⟩ := he
    exact Or.inr ⟨k,h.symm⟩

theorem infinite_special_of_unbounded_triggers
    (hu : ∀ B, ∃ q > B, Trigger a q) : Set.Infinite {q | Special q} := by
  intro hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨q,hlt,he⟩ := hu b
  exact (not_le_of_gt hlt) (hb (special_of_trigger he))

#print axioms triggers_force_recurrence
#print axioms special_of_trigger
#print axioms infinite_special_of_unbounded_triggers
end PhaseFour
