import Events
import Mathlib.NumberTheory.Bertrand

namespace EpochEvents
open PrimeGreedy PhaseFour

/-- The second prime is the immediate successor of the first among primes. -/
def NextPrime (q R : ℕ) : Prop :=
  q.Prime ∧ R.Prime ∧ q < R ∧ ∀ r, r.Prime → q < r → R ≤ r

/-- The event is located at these very same consecutive zero-based indices. -/
def PairAt (a : ℕ → ℕ) (q i : ℕ) : Prop :=
  ∃ d > 0, (q+1 = 2^d ∨ 2^d+1 = q) ∧
    ((a i = q*q ∧ a (i+1) = q*2^d) ∨ (a i = q*2^d ∧ a (i+1) = q*q))

/-- Since the pair itself contains q, its two positions are in the q epoch
exactly when the next prime has still not divided a term at the second position. -/
def InEpochTrigger (a : ℕ → ℕ) (q : ℕ) : Prop :=
  11 ≤ q ∧ ∃ R i, NextPrime q R ∧ Fresh a (i+1) R ∧ PairAt a q i

theorem forget_epoch {a q} (h : InEpochTrigger a q) : Trigger a q := by
  obtain ⟨hl,R,i,hR,_,d,hd,hgap,hpair⟩ := h
  exact ⟨hR.1,hl,i,d,hd,hgap,hpair⟩

theorem epoch_triggers_force_two (g : IsRun a p)
    (h : ∀ B, ∃ q > B, InEpochTrigger a q) : ∀ N, ∃ t ≥ N, p t = 2 := by
  apply triggers_force_recurrence g
  intro B
  obtain ⟨q,hq,he⟩ := h B
  exact ⟨q,hq,forget_epoch he⟩

theorem epoch_triggers_force_special (h : ∀ B, ∃ q > B, InEpochTrigger a q) :
    Set.Infinite {q | Special q} := by
  apply infinite_special_of_unbounded_triggers
  intro B
  obtain ⟨q,hq,he⟩ := h B
  exact ⟨q,hq,forget_epoch he⟩

private theorem next_lt_double {q R} (hn : NextPrime q R) : R < 2*q := by
  obtain ⟨s,hs,hqs,hsq⟩ := Nat.exists_prime_lt_and_le_two_mul q hn.1.ne_zero
  have hrs := hn.2.2.2 s hs hqs
  have hne : R ≠ 2*q := by
    intro h
    have hd : 2 ∣ R := h ▸ dvd_mul_right 2 q
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn.2.1).mp hd
    have := hn.1.two_le
    omega
  omega

/-- If two consecutive regular outputs skip a multiplier then every skipped
slot was previously occupied by a side choice equal to that multiplier. -/
theorem skipped_prime (g : IsRun a p) {q R t k l j : ℕ} (hn : NextPrime q R)
    (ht : 1 ≤ t) (hf : Fresh a (t+2) R)
    (hp : p t = q) (hp' : p (t+1) = q)
    (hk : a (t+1) = q*k) (hl : a (t+2) = q*l) (hkj : k < j) (hjl : j < l) :
    j.Prime := by
  have fresh (i) (hi : i ≤ t+2) : Fresh a i R := fun u hu => hf u (hu.trans hi)
  have hpos := hn.1.pos
  have hlen := Nat.mul_lt_mul_of_pos_left hjl hpos
  have hslot : Seen a (t+1) (q*j) := by
    by_contra hm
    have hmin := g.minimum (t+1) (by omega) (q*j) (Nat.mul_pos hpos (by omega))
      (hp' ▸ dvd_mul_right q j) hm
    omega
  obtain ⟨u,hu,he⟩ := hslot
  have hkpos := g.positive t ht
  rw [hk] at hkpos
  have hjpos : 1 < j := by
    by_contra! hj
    have : k = 0 := by omega
    simp [this] at hkpos
  have hqj : 2 < q*j := by
    have h := Nat.mul_le_mul hn.1.two_le (show 2 ≤ j by omega)
    omega
  have htwo : 2 ≤ u := by
    by_contra! h
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · rw [g.first] at he; omega
    · rw [g.second] at he; omega
  have htime : u ≤ t := by
    by_contra! hh
    have hh' : u = t+1 := by omega
    rw [hh', hk] at he
    have := Nat.mul_lt_mul_of_pos_left hkj hpos
    omega
  let v := u-1
  have hv : v+1 = u := by dsimp [v]; omega
  have hv1 : 1 ≤ v := by dsimp [v]; omega
  have hneq : p v ≠ q := by
    intro h
    have hmiss : ¬ Seen a v (q*k) := by
      rintro ⟨i,hi,heq⟩
      exact g.novel t ht ⟨i,by omega,heq.trans hk.symm⟩
    have hkp : 0 < k := Nat.pos_of_mul_pos_left hkpos
    have hmin := g.minimum v hv1 (q*k) (Nat.mul_pos hpos hkp)
      (h ▸ dvd_mul_right q k) hmiss
    rw [hv,he] at hmin
    exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_left hkj hpos)) hmin
  have hh := side_output_eq g hv1 hn.1 hn.2.1 (fresh v (by omega))
    (next_lt_double hn) hneq (show q ∣ a (v+1) by rw [hv,he]; exact dvd_mul_right _ _)
  rw [hv,he,Nat.mul_comm (p v) q] at hh
  have hje := Nat.eq_of_mul_eq_mul_left hpos hh
  exact hje ▸ (g.choice v hv1).1

private theorem consecutive_of_two {q k l : ℕ} (hk : 1 < k) (hkl : k < l)
    (hskip : ∀ j, k < j → j < l → j.Prime) (hc : Choice (q*k) (q*l) 2) :
    l = k+1 := by
  have hnotBoth : ¬ (2 ∣ k ∧ 2 ∣ l) := by
    rintro ⟨hd,hd'⟩
    have h1 := hd.trans (dvd_mul_left k q)
    have h2 := hd'.trans (dvd_mul_left l q)
    rcases hc.2 with hr | hf
    · rcases hr.1 with hl | hr
      · exact hl.2 h2
      · exact hr.2 h1
    · exact hf.2.1 h1
  have noInteriorEven (j) (h1 : k < j) (h2 : j < l) (hd : 2 ∣ j) : j = 2 :=
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hskip j h1 h2)).mp hd).symm
  by_contra! h
  by_cases he : 2 ∣ k
  · by_cases he' : 2 ∣ l
    · exact hnotBoth ⟨he,he'⟩
    · have hlt : k+2 < l := by omega
      have := noInteriorEven (k+2) (by omega) hlt (by omega)
      omega
  · have := noInteriorEven (k+1) (by omega) (by omega) (by omega)
    omega

/-- Interior consecutive regular outputs admit a complete two-choice test.
Indices t,t+1 are the choice times producing the adjacent outputs; t+2
is the choice time which uses them. The k=1 birth boundary is separate. -/
theorem regular_pair_iff (g : IsRun a p) {q R t k l : ℕ} (hn : NextPrime q R)
    (hq : 11 ≤ q) (ht : 1 ≤ t) (hf : Fresh a (t+2) R)
    (hp : p t = q) (hp' : p (t+1) = q)
    (hk : a (t+1) = q*k) (hl : a (t+2) = q*l) (hk1 : 1 < k) :
    p (t+2) = 2 ↔ PairAt a q (t+1) := by
  have hchoice := g.choice (t+2) (by omega)
  rw [show t+2-1 = t+1 by omega] at hchoice
  constructor
  · intro h
    have hc : Choice (q*k) (q*l) 2 := by simpa only [hk,hl,h] using hchoice
    have hpos := hn.1.pos
    have hgap := next_lt_double hn
    have novel := g.novel (t+1) (by omega)
    have hnot : ¬ Seen a t (q*l) := by
      rintro ⟨v,hv,he⟩
      exact novel ⟨v,by omega,he.trans hl.symm⟩
    have hprod := g.positive (t+1) (by omega)
    rw [hl] at hprod
    have hle := g.minimum t ht (q*l) hprod (hp ▸ dvd_mul_right q l) hnot
    rw [hk] at hle
    have hkl : k < l := by
      have := Nat.le_of_mul_le_mul_left hle hpos
      apply lt_of_le_of_ne this
      rintro rfl
      exact novel ⟨t+1,le_rfl,hk.trans hl.symm⟩
    have hs := consecutive_of_two hk1 hkl
      (fun j h1 h2 => skipped_prime g hn ht hf hp hp' hk hl h1 h2) hc
    have hfree : ¬ Seen a (t+1) (q*R) := by
      rintro ⟨i,hi,he⟩
      exact hf i (by omega) (he ▸ dvd_mul_left _ _)
    have hb := g.minimum (t+1) (by omega) (q*R) (Nat.mul_pos hpos hn.2.1.pos)
      (hp' ▸ dvd_mul_right q R) hfree
    rw [hl] at hb
    have hsmall := Nat.le_of_mul_le_mul_left hb hpos
    have hcop : k.Coprime l := by simp [hs]
    by_cases he : 2 ∣ k
    · obtain ⟨heq,d,hd,hpow⟩ := exceptional_cofactors hn.1 (by omega : 1 < l)
        (by omega : 0 < k) (by omega : ¬ 2 ∣ l) he hcop.symm (by omega) (choice_swap hc)
      exact ⟨d,hd,Or.inr (by omega),Or.inr ⟨by simpa [hpow] using hk,by simpa [heq] using hl⟩⟩
    · obtain ⟨heq,d,hd,hpow⟩ := exceptional_cofactors hn.1 hk1 (by omega : 0 < l)
        he (by omega : 2 ∣ l) hcop (by omega) hc
      exact ⟨d,hd,Or.inl (by omega),Or.inl ⟨by simpa [heq] using hk,by simpa [hpow] using hl⟩⟩
  · rintro ⟨d,hd,_,hpair | hpair⟩
    · rw [hpair.1,hpair.2] at hchoice
      exact choice_of_square_and_power hn.1 (by omega) hd hchoice
    · rw [hpair.1,hpair.2] at hchoice
      exact choice_of_square_and_power hn.1 (by omega) hd (choice_swap hchoice)

#print axioms forget_epoch
#print axioms epoch_triggers_force_two
#print axioms epoch_triggers_force_special
#print axioms skipped_prime
#print axioms regular_pair_iff
end EpochEvents
