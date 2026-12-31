import Sweep
import Sparse
import Mathlib.Data.Fintype.Prod

/-! Institution proposals. The running invariant remembers an earlier
witness against every assignment that has already been passed over. -/
namespace Neutral.Market
open Finset Relation
open scoped Classical
variable {A H : Type} (P : Market A H)
variable {O : Finset (H × A)} {b μ : A ≃ H} {h : H} {d : A}

def holds (O : Finset (H × A)) (h : H) (d : A) :=
  (h,d) ∈ O ∧ ∀ k, (k,d) ∈ O → P.u d k ≤ P.u d h

structure History (O : Finset (H × A)) : Prop where
  one : ∀ k j i, P.holds O k j → P.holds O k i → j = i
  pref : ∀ h d, (h,d) ∈ O → ∀ e, P.p h d < P.p h e → (h,e) ∈ O
  witness : ∀ ν : A ≃ H, ∀ h d, (h,d) ∈ O → P.p h d < P.p h (ν.symm h) →
    ∃ e, P.violated ν e ∧ ∃ k, (k,e) ∈ O ∧ P.u e (ν e) < P.u e k

theorem propose (t : P.History O) (free : ¬ ∃ j, P.holds O h j)
    (next : ∀ j, P.p h d < P.p h j → (h,j) ∈ O) :
    P.History (insert (h,d) O) := by
  constructor
  · have backed : ∀ k j, P.holds (insert (h,d) O) k j →
        (k,j) = (h,d) ∨ P.holds O k j := by
      rintro k j ⟨z, w⟩
      exact (mem_insert.mp z).imp_right (fun m => ⟨m, fun i p => w i (mem_insert_of_mem p)⟩)
    intro k i j x y
    rcases backed k i x with ei|u <;> rcases backed k j y with ej|v
    · exact (Prod.mk.inj (ei.trans ej.symm)).2
    · exact False.elim (free ⟨j, (Prod.mk.inj ei).1 ▸ v⟩)
    · exact False.elim (free ⟨i, (Prod.mk.inj ej).1 ▸ u⟩)
    · exact t.one k i j u v
  · intro k e z a hi
    rcases mem_insert.mp z with eq|w
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact mem_insert_of_mem (next a hi)
    · exact mem_insert_of_mem (t.pref k e w a hi)
  intro ν f e z hi
  have old : ∀ k j, (k,j) ∈ O → P.p k j < P.p k (ν.symm k) →
      ∃ a, P.violated ν a ∧ ∃ g, (g,a) ∈ insert (h,d) O ∧ P.u a (ν a) < P.u a g := by
    intro k j m p
    obtain ⟨a, v, g, o, u⟩ := t.witness ν k j m p
    exact ⟨a, v, g, mem_insert_of_mem o, u⟩
  rcases mem_insert.mp z with eq|w
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    let a := ν.symm f
    have v : ν a = f := ν.apply_symm_apply f
    have hit := next a hi
    have nr : ¬ ∀ k, (k,a) ∈ O → P.u a k ≤ P.u a f :=
      fun u => free ⟨a, hit, u⟩
    push Not at nr
    obtain ⟨k, o, g⟩ := nr
    have diff : a ≠ ν.symm k := fun r =>
      ne_of_lt g (congrArg (P.u a) (ν.symm.injective r))
    rcases lt_or_gt_of_ne (fun z => diff (P.strictP k z) : P.p k a ≠ P.p k (ν.symm k)) with p|p
    · exact old k a o p
    · rw [← v] at g
      exact ⟨a, ⟨k, g, p⟩, k, mem_insert_of_mem o, g⟩
  · exact old f e w hi

theorem onto_balanced [Finite A] (e : A ≃ H) (f : A → H) (inj : Function.Injective f) :
    Function.Surjective f := by
  have z := Finite.injective_iff_surjective.mp (e.symm.injective.comp inj)
  intro h
  obtain ⟨a, b⟩ := z (e.symm h)
  exact ⟨a, e.symm.injective b⟩

theorem missing [Fintype A] [Fintype H] (e : A ≃ H) (history : P.History O) (free : ¬∃ j, P.holds O h j) :
    ∃ j, (h,j) ∉ O := by
  by_contra! all
  have pick : ∀ j, ∃ k, P.holds O k j := by
    intro j
    obtain ⟨k, m, max⟩ := (univ.filter (fun k => (k,j) ∈ O)).exists_max_image (P.u j)
      ⟨h, mem_filter.mpr ⟨mem_univ _, all j⟩⟩
    exact ⟨k, (mem_filter.mp m).2, fun g u => max g (mem_filter.mpr ⟨mem_univ _, u⟩)⟩
  choose f hf using pick
  have unique := history.one
  have inj : Function.Injective f := by
    intro i j v
    exact unique (f j) i j (v ▸ hf i) (hf j)
  obtain ⟨j, z⟩ := onto_balanced e f inj h
  exact free ⟨j, z ▸ hf j⟩

theorem open_offer [Fintype A] [Fintype H] (e : A ≃ H) (t : P.History O)
    (free : ¬∃ j, P.holds O h j) :
    ∃ o, o ∉ O ∧ P.History (insert o O) := by
  obtain ⟨j, a⟩ := P.missing e t free
  obtain ⟨i, b, m⟩ := (univ.filter (fun j => (h,j) ∉ O)).exists_max_image (P.p h)
    ⟨j, mem_filter.mpr ⟨mem_univ _, a⟩⟩
  refine ⟨(h,i), (mem_filter.mp b).2, P.propose t free ?_⟩
  exact fun k g => not_not.mp fun z =>
    not_lt_of_ge (m k (mem_filter.mpr ⟨mem_univ _, z⟩)) g

theorem completed [Fintype A] [Fintype H] (e : A ≃ H) :
    ∃ O, P.History O ∧ ∀ k, ∃ j, P.holds O k j := by
  have zero : P.History ∅ := by
    constructor
    · exact fun _ _ _ m => False.elim (notMem_empty _ m.1)
    · exact fun _ _ m => False.elim (notMem_empty _ m)
    · exact fun _ _ _ m => False.elim (notMem_empty _ m)
  obtain ⟨B, z, m⟩ := (univ.filter P.History).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, zero⟩⟩
  have t := (mem_filter.mp z).2
  refine ⟨B, t, fun k => ?_⟩
  by_contra f
  obtain ⟨o, u, g⟩ := P.open_offer e t f
  have b := m (insert o B) (mem_filter.mpr ⟨mem_univ _, g⟩)
  rw [card_insert_of_notMem u] at b
  omega

/-- A stable outcome that supplies the initial dominance test. -/
def Base (b : A ≃ H) : Prop :=
  (∀ d, ¬P.violated b d) ∧
  ∀ ν : A ≃ H, ¬P.belowCap ν b → ∃ i, P.violated ν i ∧ P.u i (ν i) < P.u i (b i)

theorem held_base (t : P.History O) (hold : ∀ i, P.holds O (b i) i) : P.Base b := by
  constructor
  · rintro i ⟨k, u, p⟩
    have o := (hold (b.symm k)).1
    rw [Equiv.apply_symm_apply] at o
    exact not_lt_of_ge ((hold i).2 k (t.pref k _ o i p)) u
  · intro ν n
    unfold belowCap at n
    push Not at n
    obtain ⟨d, g⟩ := n
    have diff : d ≠ ν.symm (b d) := fun s => ne_of_lt g
      (congrArg (P.u d) ((congrArg ν s).trans (ν.apply_symm_apply (b d))))
    have z : P.p (b d) d ≠ P.p (b d) (ν.symm (b d)) := fun r => diff (P.strictP _ r)
    rcases lt_or_gt_of_ne z with p|p
    · obtain ⟨i, v, h, o, l⟩ := t.witness ν (b d) d (hold d).1 p
      exact ⟨i, v, lt_of_lt_of_le l ((hold i).2 h o)⟩
    · exact ⟨d, ⟨b d, g, p⟩, g⟩

theorem base_exists [Fintype A] [Fintype H] (e : A ≃ H) : ∃ b, P.Base b := by
  obtain ⟨O, t, set⟩ := P.completed e
  choose f hf using set
  have inj : Function.Injective f := by
    intro k j z
    have g : P.holds O k (f j) := z ▸ hf k
    have u := hf j
    exact P.strictU _ (le_antisymm (u.2 k g.1) (g.2 j u.1))
  let p := Equiv.ofBijective f ⟨inj, onto_balanced e.symm f inj⟩
  refine ⟨p.symm, P.held_base t ?_⟩
  intro i
  have w : P.holds O (p.symm i) (p (p.symm i)) := hf _
  rwa [Equiv.apply_symm_apply] at w

theorem early_no (z : P.Base b) (n : ¬ P.belowCap μ b) : P.correction μ b :=
  ⟨z.2 μ n, fun d v => False.elim (z.1 d v)⟩

/-- Full balanced characterization, with no trace or stability hypothesis. -/
theorem recognition [Fintype A] [Fintype H] (μ : A ≃ H) :
    P.neutral μ ↔ ∃ T : Trace P, T.goal = μ ∧
      ¬ ∃ d, P.violated μ d ∧ TransGen T.sparse (.inr d) (.inr d) := by
  constructor
  · intro n
    obtain ⟨b, z⟩ := P.base_exists μ
    have low : P.belowCap μ b :=
      not_not.mp fun e => n ⟨b, P.early_no z e⟩
    obtain ⟨T, _, last⟩ := P.trace_exists z.1 low
    refine ⟨T, last, ?_⟩
    subst μ
    exact T.sparse_criterion.mp n
  · rintro ⟨T, rfl, p⟩
    exact T.sparse_criterion.mpr p

#print axioms propose
#print axioms base_exists
#print axioms early_no
#print axioms recognition
end Neutral.Market
