import Criterion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A trace exists from every stable lower bound. The sweep takes any
single cycle of highest-priority capped claimants at each step. -/
namespace Neutral.Market
open Finset
open scoped Classical
variable {A H : Type} (P : Market A H)
variable {μ b c : A ≃ H}

def belowCap (μ b : A ≃ H) : Prop := ∀ d, P.u d (b d) ≤ P.u d (μ d)

def claims (μ b : A ≃ H) (h : H) (d : A) : Prop :=
  P.u d (b d) < P.u d h ∧ P.u d h ≤ P.u d (μ d)

def quiet (μ b : A ≃ H) : Prop :=
  ∀ h d, P.claims μ b h d → P.p h d ≤ P.p h (b.symm h)

def top (μ b : A ≃ H) (i d : A) :=
  P.claims μ b (b i) d ∧ ∀ j, P.claims μ b (b i) j → P.p (b i) j ≤ P.p (b i) d

structure Step (μ b c : A ≃ H) : Prop where
  up : ∀ d, P.u d (b d) ≤ P.u d (c d)
  down : ∀ h, P.p h (c.symm h) ≤ P.p h (b.symm h)
  best : ∀ i, b i ≠ c i → ∀ d, P.claims μ b (b i) d → P.p (b i) d ≤ P.p (b i) (c.symm (b i))
  ring : ∀ S : Set A, S.Nonempty → (∀ i ∈ S, b i ≠ c i ∧ c.symm (b i) ∈ S) →
    ∀ i, b i ≠ c i → i ∈ S

theorem quiet_step (q : P.quiet μ b) (s : P.Step μ b c) : P.quiet μ c := by
  intro h d u
  obtain ⟨i, rfl⟩ := b.surjective h
  have w : P.claims μ b (b i) d := ⟨lt_of_le_of_lt (s.up d) u.1, u.2⟩
  by_cases z : b i = c i
  · have e : c.symm (b i) = b.symm (b i) := by
      rw [Equiv.symm_apply_apply, z, Equiv.symm_apply_apply]
    rw [e]; exact q _ d w
  · exact s.best i z _ w

theorem top_exists [Fintype A] (low : P.belowCap μ b) (i : A) (h : b i ≠ μ i) :
    ∃ d, b d ≠ μ d ∧ P.top μ b i d := by
  let D := univ.filter (P.claims μ b (b i))
  let e := μ.symm (b i)
  have eq : μ e = b i := μ.apply_symm_apply _
  have z : b e ≠ μ e := by
    intro r
    have t := b.injective (r.trans eq)
    exact h ((congrArg b t).symm.trans (r.trans (congrArg μ t)))
  have wants : P.claims μ b (b i) e := by
    have lt := lt_of_le_of_ne (low e) (fun p => z (P.strictU e p))
    rw [eq] at lt
    exact ⟨lt, by rw [eq]⟩
  obtain ⟨d, hd, high⟩ := D.exists_max_image (P.p (b i))
    ⟨e, mem_filter.mpr ⟨mem_univ _, wants⟩⟩
  have u := (mem_filter.mp hd).2
  exact ⟨d, fun t => ne_of_lt (lt_of_lt_of_le u.1 u.2) (congrArg (P.u d) t),
    u, fun j p => high j (mem_filter.mpr ⟨mem_univ _, p⟩)⟩

theorem advance [Fintype A] (low : P.belowCap μ b) (q : P.quiet μ b) (n : b ≠ μ) :
    ∃ c, P.Step μ b c ∧ P.belowCap μ c ∧ ∃ d, P.u d (b d) < P.u d (c d) := by
  let U : Set A := {i | b i ≠ μ i}
  have ne : U.Nonempty := by
    by_contra m
    exact n (Equiv.ext fun d => not_not.mp (fun z => m ⟨d, z⟩))
  obtain ⟨S, g, sn, _, choose, outside, ring⟩ :=
    select_exchange U ne (P.top μ b) (P.top_exists low)
  let c := g.symm.trans b
  have back (i : A) : c.symm (b i) = g i := by simp [c]
  have give (i : A) : c (g i) = b i := by simp [c]
  have stay (i : A) (m : i ∉ S) : c i = b i := by
    have a := give i
    rwa [outside i m] at a
  have moved (i : A) (m : b i ≠ c i) : i ∈ S := not_not.mp (fun v => m (stay i v).symm)
  have bounds (d : A) : P.u d (b d) ≤ P.u d (c d) ∧ P.u d (c d) ≤ P.u d (μ d) := by
    obtain ⟨i, rfl⟩ := g.surjective d
    by_cases s : i ∈ S
    · rw [give]
      exact ⟨(choose i s).2.1.1.le, (choose i s).2.1.2⟩
    · rw [outside i s, stay i s]
      exact ⟨le_rfl, low i⟩
  obtain ⟨i, si⟩ := sn
  refine ⟨c, ⟨fun d => (bounds d).1, ?_, ?_, ?_⟩, fun d => (bounds d).2, g i, ?_⟩
  · intro h
    obtain ⟨j, rfl⟩ := b.surjective h
    rw [back]
    by_cases s : j ∈ S
    · exact q _ _ (choose j s).2.1
    · rw [outside j s, Equiv.symm_apply_apply]
  · intro j m d u
    rw [back]
    exact (choose j (moved j m)).2.2 d u
  · intro B live closed j m
    apply ring B live _ (moved j m)
    intro t v
    obtain ⟨diff, toB⟩ := closed t v
    exact ⟨moved t diff, by rwa [back] at toB⟩
  · rw [give]
    exact (choose i si).2.1.1

def chain (μ b : A ≃ H) : Prop :=
  ∃ (m : ℕ → A ≃ H) (k : ℕ), m 0 = b ∧ (∀ t, k ≤ t → m t = μ) ∧
    ∀ t, P.Step μ (m t) (m (t+1))

theorem sweep [Fintype A] (low : P.belowCap μ b) (q : P.quiet μ b) : P.chain μ b := by
  let pot (c : A ≃ H) := ∑ d, (P.u d (μ d) - P.u d (c d))
  suffices ∀ n c, pot c = n → P.belowCap μ c → P.quiet μ c → P.chain μ c from
    this _ b rfl low q
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x e cap quiet
    by_cases eq : x = μ
    · subst x
      refine ⟨fun _ => μ, 0, rfl, fun _ _ => rfl, fun _ =>
        ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ m => False.elim (m rfl),
          fun _ _ _ _ m => False.elim (m rfl)⟩⟩
    obtain ⟨y, step, capy, d, improve⟩ := P.advance cap quiet eq
    have less : pot y < n := by
      rw [← e]
      apply Finset.sum_lt_sum
      · intro j _
        exact Nat.sub_le_sub_left (step.up j) _
      · refine ⟨d, mem_univ _, ?_⟩
        have u := capy d
        omega
    obtain ⟨m, k, first, last, s⟩ :=
      ih (pot y) less y rfl capy (P.quiet_step quiet step)
    let f : ℕ → A ≃ H := fun n => match n with
      | 0 => x
      | t+1 => m t
    refine ⟨f, k+1, rfl, ?_, ?_⟩
    · rintro (_|t) z
      · omega
      · exact last t (Nat.le_of_succ_le_succ z)
    · rintro (_|t)
      · change P.Step μ x (m 0)
        rwa [first]
      · exact s t

theorem trace_exists [Fintype A] (stable : ∀ i, ¬ P.violated b i)
    (low : P.belowCap μ b) : ∃ T : Trace P, T.m 0 = b ∧ T.goal = μ := by
  have q : P.quiet μ b := fun h i w =>
    le_of_not_gt (fun p => stable i ⟨h, w.1, p⟩)
  obtain ⟨m, k, first, last, step⟩ := P.sweep low q
  have fin := last k le_rfl
  refine ⟨⟨m, k, fun t z => (last t z).trans fin.symm, by rwa [first],
    fun t => (step t).up, fun t => (step t).down, ?_, fun t => (step t).ring⟩,
    first, fin⟩
  intro r i a d w u
  rw [fin] at u
  exact (step r).best i a d ⟨w, u⟩

#print axioms sweep
#print axioms advance
#print axioms trace_exists
end Neutral.Market
