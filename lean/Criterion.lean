import Winners
import Obstruction
import Mathlib.Data.Fintype.Powerset

/-! Extract a cyclic exchange and verify the full priority-correcting
adjustment definition. Combine both directions for a supplied trace. -/
namespace Neutral
open Finset
open scoped Classical
variable {A H : Type}

theorem select_exchange [Fintype A] (U : Set A) (ne : U.Nonempty) (R : A → A → Prop)
    (step : ∀ i ∈ U, ∃ j ∈ U, R i j) :
    ∃ (S : Set A) (g : Equiv.Perm A), S.Nonempty ∧ S ⊆ U ∧
      (∀ i ∈ S, g i ∈ S ∧ R i (g i)) ∧ (∀ i ∉ S, g i = i) ∧
      ∀ B : Set A, B.Nonempty → (∀ i ∈ B, i ∈ S ∧ g i ∈ B) → S ⊆ B := by
  have opt : ∀ i, ∃ j, i ∈ U → j ∈ U ∧ R i j := by
    intro i
    by_cases u : i ∈ U
    · obtain ⟨j, h⟩ := step i u
      exact ⟨j, fun _ => h⟩
    · exact ⟨i, fun v => False.elim (u v)⟩
  choose f hf using opt
  let D : Finset (Finset A) := univ.filter fun B =>
    B.Nonempty ∧ (∀ i ∈ B, i ∈ U) ∧ (∀ i ∈ B, f i ∈ B)
  have ex : D.Nonempty := by
    obtain ⟨x, hx⟩ := ne
    refine ⟨univ.filter (· ∈ U), mem_filter.mpr ⟨mem_univ _, ⟨x, by simpa⟩,
      fun i z => (mem_filter.mp z).2, ?_⟩⟩
    exact fun i z => mem_filter.mpr ⟨mem_univ _, (hf i (mem_filter.mp z).2).1⟩
  obtain ⟨B, hB, min⟩ := D.exists_min_image card ex
  obtain ⟨_, live, sub, maps⟩ := mem_filter.mp hB
  have cont : B.image f ⊆ B := by
    intro i v
    obtain ⟨j, a, rfl⟩ := mem_image.mp v
    exact maps j a
  have eq : B.image f = B := by
    apply eq_of_subset_of_card_le cont
    apply min
    exact mem_filter.mpr ⟨mem_univ _, live.image f, fun i a => sub i (cont a),
      fun i a => mem_image_of_mem f (cont a)⟩
  let g := fun i => if i ∈ B then f i else i
  have onto : Function.Surjective g := by
    intro j
    by_cases z : j ∈ B
    · have m : j ∈ B.image f := by rwa [eq]
      obtain ⟨i, a, rfl⟩ := mem_image.mp m
      exact ⟨i, ite_eq_left a⟩
    · exact ⟨j, ite_eq_right z⟩
  let p := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  refine ⟨↑B, p, live, fun i => sub i, ?_, fun i h => ite_eq_right h, ?_⟩
  · intro i h
    have z : p i = f i := ite_eq_left h
    rw [z]
    exact ⟨maps i h, (hf i (sub i h)).2⟩
  · intro K neK stay
    let L := univ.filter (· ∈ K)
    have subL : L ⊆ B := fun i z => (stay i (mem_filter.mp z).2).1
    have inD : L ∈ D := by
      obtain ⟨j, u⟩ := neK
      refine mem_filter.mpr ⟨mem_univ _, ⟨j, by simpa [L]⟩,
        fun i h => sub i (subL h), ?_⟩
      intro i h
      have e : p i = f i := ite_eq_left (subL h)
      exact mem_filter.mpr ⟨mem_univ _, e ▸ (stay i (mem_filter.mp h).2).2⟩
    have z := eq_of_subset_of_card_le subL (min L inD)
    intro i a
    have l : i ∈ L := by rw [z]; exact a
    exact (mem_filter.mp l).2

namespace Trace
variable {P : Market A H} (T : Trace P)
variable {a : A} {S : Set A} {g : Equiv.Perm A}

theorem protects (pick : ∀ i ∈ S, T.Choice a i (g i))
    (fix : ∀ i ∉ S, g i = i) :
    ∀ d, P.violated (g.symm.trans (T.seat a)) d →
      P.u d (T.goal d) ≤ P.u d (g.symm.trans (T.seat a) d) := by
  let ν := g.symm.trans (T.seat a)
  have up : ∀ d, P.u d (T.seat a d) ≤ P.u d (ν d) := by
    intro d
    obtain ⟨i, rfl⟩ := g.surjective d
    change P.u (g i) _ ≤ P.u _ (T.seat a (g.symm (g i)))
    rw [Equiv.symm_apply_apply]
    by_cases s : i ∈ S
    · exact (pick i s).wants.2.le
    · rw [fix i s]
  intro d v
  by_contra! loses
  have b : T.active a d := by
    intro same
    have h := up d
    rw [same] at h
    exact not_lt_of_ge h loses
  obtain ⟨h, u, p⟩ := v
  obtain ⟨i, rfl⟩ := (T.seat a).surjective h
  change P.p _ (g ((T.seat a).symm (T.seat a i))) < _ at p
  rw [Equiv.symm_apply_apply] at p
  have w := lt_of_le_of_lt (up d) u
  by_cases s : i ∈ S
  · exact not_lt_of_ge ((pick i s).safe d b w) p
  · rw [fix i s] at p
    have z : P.violated (T.seat a) d :=
      ⟨_, w, by rwa [Equiv.symm_apply_apply]⟩
    exact b (T.settled (T.closed_below a) (T.violation_cut (T.closed_below a) z).1)

theorem flagged_correction [Fintype A] (flag : T.flagged) :
    ∃ ν, P.correction T.goal ν := by
  obtain ⟨a, mark, c⟩ := flag
  have s : T.pool a a := Or.inl ⟨c, c⟩
  let U : Set A := {i | T.pool a i}
  have ex : ∀ i ∈ U, ∃ j ∈ U, T.Choice a i j := by
    intro i h
    obtain ⟨j, v⟩ := T.choice_exists h
    exact ⟨j, v.pool, v⟩
  obtain ⟨S, g, ne, sub, good, fix, _⟩ := select_exchange U ⟨a, s⟩ (T.Choice a) ex
  have pick : ∀ i ∈ S, T.Choice a i (g i) := fun i h => (good i h).2
  obtain ⟨i, _, v, w⟩ := T.closed_win mark S ne (fun _ h => sub h) g
    (fun i h => (good i h).1) pick
  refine ⟨g.symm.trans (T.seat a), ⟨g i, v, ?_⟩, T.protects pick fix⟩
  rwa [Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Recognition from the raw chronological trace. The initial stable
assignment can be any stable lower bound; no legal matching lattice,
precomputed SCC certificate, or order ideal is assumed. -/
theorem criterion [Fintype A] : P.neutral T.goal ↔ ¬T.flagged := by
  constructor
  · exact fun n f => n (T.flagged_correction f)
  · rintro notFlag ⟨_, p⟩
    exact notFlag (T.correction_flagged p)

#print axioms protects
#print axioms flagged_correction
#print axioms criterion
end Trace
end Neutral
