import PrimeGreedy
import Mathlib.Data.Nat.Prime.Infinite

/-! Canonical infinite sequence for the written (symmetric-difference) rule,
with positions numbered from zero. The choice at index zero has no output. -/
namespace PrimeGreedy

theorem choice_exists_pos {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∃ s, Choice u v s := by
  classical
  let D := (Finset.range (u + v + 1)).filter fun r => r.Prime ∧ Exclusive u v r
  have memD (r : ℕ) : r ∈ D ↔ r.Prime ∧ Exclusive u v r := by
    simp only [D, Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    rcases h.2 with h | h
    · have := Nat.le_of_dvd hu h.1
      omega
    · have := Nat.le_of_dvd hv h.1
      omega
  by_cases h : D.Nonempty
  · have hm := (memD _).1 (Finset.max'_mem D h)
    exact ⟨D.max' h,hm.1,Or.inl ⟨hm.2,fun r hr he => Finset.le_max' D r ((memD r).2 ⟨hr,he⟩)⟩⟩
  · have hex : ∃ r : ℕ, r.Prime ∧ ¬ r ∣ u ∧ ¬ r ∣ v := by
      obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (u+v+1)
      exact ⟨r,hp,fun hd => by have := Nat.le_of_dvd hu hd; omega,
        fun hd => by have := Nat.le_of_dvd hv hd; omega⟩
    obtain ⟨hp,hu',hv'⟩ := Nat.find_spec hex
    exact ⟨Nat.find hex,hp,Or.inr ⟨fun r hr he => h ⟨r,(memD r).2 ⟨hr,he⟩⟩,
      hu',hv',fun r hr ha hb => Nat.find_min' hex ⟨hr,ha,hb⟩⟩⟩

theorem choice_unique {u v p q : ℕ} (hp : Choice u v p) (hq : Choice u v q) :
    p = q := by
  rcases hp with ⟨hp,hp'|hp'⟩ <;> rcases hq with ⟨hq,hq'|hq'⟩
  · exact le_antisymm (hq'.2 _ hp hp'.1) (hp'.2 _ hq hq'.1)
  · exact False.elim (hq'.1 _ hp hp'.1)
  · exact False.elim (hp'.1 _ hq hq'.1)
  · exact le_antisymm (hp'.2.2.2 _ hq hq'.2.1 hq'.2.2.1)
      (hq'.2.2.2 _ hp hp'.2.1 hp'.2.2.1)

noncomputable def selectedPrime (u v : ℕ) : ℕ := by
  classical
  exact if h : ∃ p, Choice u v p then h.choose else 2

private theorem selected_spec {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Choice u v (selectedPrime u v) := by
  classical
  unfold selectedPrime
  rw [dif_pos (choice_exists_pos hu hv)]
  exact (choice_exists_pos hu hv).choose_spec

private theorem selected_positive (u v : ℕ) : 0 < selectedPrime u v := by
  classical
  unfold selectedPrime
  split
  next h => exact h.choose_spec.1.pos
  next => decide

private def Candidate {n : ℕ} (f : Fin n → ℕ) (s m : ℕ) :=
  0 < m ∧ s ∣ m ∧ ∀ i, f i ≠ m

private theorem next_exists {n : ℕ} (f : Fin n → ℕ) (s : ℕ) (hs : 0 < s) :
    ∃ m, Candidate f s m := by
  let M := Finset.univ.sup f
  have hl : M < s * (M+1) := by
    have h : 1 * (M+1) ≤ s * (M+1) := Nat.mul_le_mul_right (M+1) hs
    exact (Nat.lt_succ_self M).trans_le (by simpa using h)
  refine ⟨s*(M+1), by omega, dvd_mul_right _ _, fun i => ?_⟩
  have hi : f i ≤ M := Finset.le_sup (Finset.mem_univ i)
  omega

private noncomputable def nextTerm {n : ℕ} (f : Fin n → ℕ) (u v : ℕ) : ℕ := by
  classical
  exact Nat.find (next_exists f _ (selected_positive u v))

noncomputable def canonicalTerms : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n+2 => nextTerm (fun i : Fin (n+2) => canonicalTerms i.val)
      (canonicalTerms n) (canonicalTerms (n+1))
termination_by i => i
decreasing_by all_goals first | exact i.isLt | omega

noncomputable def canonicalChoices (t : ℕ) := selectedPrime (canonicalTerms (t-1)) (canonicalTerms t)

private theorem canonical_candidate (n : ℕ) :
    Candidate (fun i : Fin (n+2) => canonicalTerms i.val) (canonicalChoices (n+1))
      (canonicalTerms (n+2)) := by
  classical
  rw [canonicalTerms.eq_3]
  simp only [canonicalChoices, Nat.add_sub_cancel, nextTerm]
  exact Nat.find_spec _

private theorem canonical_positive (n : ℕ) : 0 < canonicalTerms n := by
  cases n with
  | zero => rw [canonicalTerms.eq_1]; decide
  | succ n =>
    cases n with
    | zero => rw [canonicalTerms.eq_2]; decide
    | succ n => exact (canonical_candidate n).1

theorem canonical_isRun : IsRun canonicalTerms canonicalChoices where
  first := canonicalTerms.eq_1
  second := canonicalTerms.eq_2
  choice t _ := selected_spec (canonical_positive _) (canonical_positive _)
  positive t _ := canonical_positive _
  divides t ht := by
    obtain ⟨n,rfl⟩ : ∃ n, t = n+1 := ⟨t-1,by omega⟩
    exact (canonical_candidate n).2.1
  novel t ht := by
    obtain ⟨n,rfl⟩ : ∃ n, t = n+1 := ⟨t-1,by omega⟩
    rintro ⟨i,hi,h⟩
    exact (canonical_candidate n).2.2 ⟨i,by omega⟩ h
  minimum t ht m hpos hd hf := by
    classical
    obtain ⟨n,rfl⟩ : ∃ n, t = n+1 := ⟨t-1,by omega⟩
    change canonicalTerms (n+2) ≤ m
    rw [canonicalTerms.eq_3]
    unfold nextTerm
    exact Nat.find_min' _ ⟨hpos,hd,fun i he => hf ⟨i.val, by omega, he⟩⟩

theorem terms_eq_canonical {a p : ℕ → ℕ} (g : IsRun a p) : a = canonicalTerms := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact g.first.trans canonical_isRun.first.symm
    | 1 => exact g.second.trans canonical_isRun.second.symm
    | n+2 =>
      have hc := g.choice (n+1) (by omega)
      have hc' := canonical_isRun.choice (n+1) (by omega)
      simp only [Nat.add_sub_cancel] at hc hc'
      rw [ih n (by omega), ih (n+1) (by omega)] at hc
      have he := choice_unique hc hc'
      have hseen (m : ℕ) : Seen a (n+1) m ↔ Seen canonicalTerms (n+1) m := by
        constructor <;> rintro ⟨j,hj,hm⟩
        · exact ⟨j,hj,(ih j (by omega)).symm.trans hm⟩
        · exact ⟨j,hj,(ih j (by omega)).trans hm⟩
      apply le_antisymm
      · exact g.minimum _ (by omega) _ (canonical_positive _)
          (he ▸ canonical_isRun.divides _ (by omega))
          ((canonical_isRun.novel _ (by omega)) ∘ (hseen _).mp)
      · exact canonical_isRun.minimum _ (by omega) _ (g.positive _ (by omega))
          (he ▸ g.divides _ (by omega)) ((g.novel _ (by omega)) ∘ (hseen _).mpr)

theorem isRun_iff_canonical (a p : ℕ → ℕ) : IsRun a p ↔
    a = canonicalTerms ∧ ∀ t ≥ 1, p t = canonicalChoices t := by
  constructor
  · intro g
    obtain rfl := terms_eq_canonical g
    exact ⟨rfl, fun t ht => choice_unique (g.choice t ht) (canonical_isRun.choice t ht)⟩
  · rintro ⟨rfl,hp⟩
    exact { canonical_isRun with
      choice := fun t ht => hp t ht ▸ canonical_isRun.choice t ht
      divides := fun t ht => hp t ht ▸ canonical_isRun.divides t ht
      minimum := fun t ht m hm hd =>
        canonical_isRun.minimum t ht m hm (hp t ht ▸ hd) }

theorem canonical_injective : Function.Injective canonicalTerms := by
  intro i j hij
  wlog hle : i ≤ j generalizing i j
  · exact (this hij.symm (by omega)).symm
  by_contra hn
  match j with
  | 0 => omega
  | 1 =>
    have hi : i=0 := by omega
    rw [hi,canonical_isRun.first,canonical_isRun.second] at hij
    omega
  | k+2 => exact canonical_isRun.novel (k+1) (by omega) ⟨i,by omega,hij⟩

/-- The seed-dependent run always uses the symmetric-difference branch at
inputs 3,6. The union-based Mathematica example would select 3. -/
theorem selected_three_six : selectedPrime 3 6 = 2 := by
  apply choice_unique (selected_spec (by decide) (by decide))
  refine ⟨Nat.prime_two,Or.inl ⟨Or.inr ⟨by decide,by decide⟩,?_⟩⟩
  intro r hr h
  rcases h with h | h
  · exact False.elim (h.2 (dvd_trans h.1 (by decide : 3 ∣ 6)))
  · have hd : r ∣ 2*3 := h.1
    rcases hr.dvd_mul.mp hd with hd | hd
    · exact Nat.le_of_dvd (by decide) hd
    · exact False.elim (h.2 hd)

#print axioms selected_three_six

/-- One-based upper bound and uniqueness of the actual prime term. -/
theorem canonical_prime_arrival {q : ℕ} (hq : q.Prime) :
    ∃ i, i+1 ≤ (q-1)^2+2 ∧ canonicalTerms i = q ∧
      ∀ j, canonicalTerms j = q → j = i := by
  obtain ⟨i,hi,he,_⟩ := prime_appears_without_larger canonical_isRun hq
  exact ⟨i,by omega,he,fun j hj => canonical_injective (hj.trans he.symm)⟩

theorem canonical_prime_order {i j : ℕ} (hi : (canonicalTerms i).Prime)
    (hlt : canonicalTerms i < canonicalTerms j) (hj : (canonicalTerms j).Prime) : i < j :=
  prime_terms_in_order canonical_isRun hi hlt hj

theorem canonical_coverage_iff :
    (∀ m : ℕ, 0 < m → ∃ i, canonicalTerms i = m) ↔
      ∀ q : ℕ, q.Prime → ∀ N : ℕ, ∃ t ≥ N, canonicalChoices t = q :=
  coverage_iff_choice_unbounded canonical_isRun

#print axioms canonical_prime_arrival
#print axioms canonical_prime_order
#print axioms canonical_coverage_iff
#print axioms choice_exists_pos
#print axioms choice_unique
#print axioms canonical_isRun
#print axioms terms_eq_canonical
#print axioms isRun_iff_canonical
#print axioms canonical_injective
end PrimeGreedy
