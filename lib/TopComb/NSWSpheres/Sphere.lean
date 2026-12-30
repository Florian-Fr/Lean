module

public import TopComb.NSWSpheres.Squares
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere

/-!
# The sphere property

All ridges meet two facets. For the ridges involving an apex this
uses the coordinate lines and squares of the corresponding region.
Together with the explicit shelling this gives a combinatorial sphere
by the theorem of Danaraj and Klee.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres
open Tile

variable {d : ℕ} {x y z : Cell d} {i j r : Fin d} {n k l : ℤ} {a b t : Bool}
    {c : Cell d → Prop} {F G R : Finset (V d)}

open PreAbstractSimplicialComplex

theorem node_double (h : i ≠ j) (hx : Wall n c k x i b) :
    Double n c (node x i b j a k) := by
  have he (F G : Finset (V d)) : (Panel n c F ∧ F = G) ↔ Panel n c G ∧ F = G := by
    grind
  have hc := commute x a b h.symm
  by_cases hz : Region n c k (shift (shift x i b) j a)
  · have hy := (no_checker h hx.1 hz).resolve_left hx.2
    refine ⟨(side x i b k).face, (side (shift x i b) j a k).face, side_ne_other h,
      fun F => ?_⟩
    rw [node_iff h]
    simp only [and_or_left, he F, side_face, panel_wall, hc, hx.1, hx.2, hy, hz]
    tauto
  by_cases hy : Region n c k (shift x j a)
  · refine ⟨(side x i b k).face, (side (shift x j a) i b k).face, side_ne_shift h,
      fun F => ?_⟩
    rw [node_iff h]
    simp only [and_or_left, he F, side_face, panel_wall, hc, hx.1, hx.2, hy, hz]
    tauto
  refine ⟨(side x i b k).face, (side x j a k).face, side_ne_other h, fun F => ?_⟩
  rw [node_iff h]
  simp only [and_or_left, he F, side_face, panel_wall, hc, hx.1, hx.2, hy, hz]
  tauto

theorem delete_panel (hp : Panel n c F) {v : V d} (hv : v ∈ F) :
    Double n c (F.erase v) := by
  cases hp with
  | @flat x h =>
    obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp hv
    exact horizontal (x := x) (i := i) (b := b) (F := cube x) ⟨.flat h, erase_subset _ _⟩
  | @wall x i b k h ho =>
    rcases mem_insert.mp hv with rfl|hv
    · rw [erase_insert ap_not_ridge]
      exact horizontal (F := insert (ap k) (ridge x i b)) ⟨.wall h ho, subset_insert _ _⟩
    obtain ⟨hn, hu⟩ := mem_erase.mp hv
    obtain ⟨⟨j, a⟩, _, rfl⟩ := mem_image.mp hu
    by_cases he : i = j
    · subst j
      have hh : a = (!b) := by cases a <;> cases b <;> simp at hn ⊢
      subst a
      exact line_incident h i b
    exact node_double (a := a) he ⟨h, ho⟩

/-- The sphere associated to the choices of diagonal triangulations. -/
def sphere (n : ℤ) (c : Cell d → Prop) := generated (closed n c)

theorem mem_sphere (hn : 0 < n) :
    R ∈ sphere n c ↔ R.Nonempty ∧ ∃ F, Panel n c F ∧ R ⊆ F := by
  rw [sphere, generated_iff]
  constructor
  · rintro ⟨h, t, ht, hs⟩
    exact ⟨h, _, (panel_iff hn).mpr ⟨t, ht, rfl⟩, hs⟩
  rintro ⟨h, F, hf, hs⟩
  obtain ⟨t, ht, rfl⟩ := (panel_iff hn).mp hf
  exact ⟨h, t, ht, hs⟩

theorem top_iff (hn : 0 < n) (hd : 2 ≤ d) :
    Panel n c F ↔ F ∈ sphere n c ∧ F.card = 2*d := by
  refine ⟨fun h => ⟨(mem_sphere hn).mpr ⟨card_pos.mp (by rw [h.card]; omega), _, h,
    Subset.rfl⟩, h.card⟩, ?_⟩
  rintro ⟨h, hc⟩
  obtain ⟨_, G, hg, hs⟩ := (mem_sphere hn).mp h
  rwa [eq_of_subset_of_card_le hs (by rw [hg.card, hc])]

theorem two_panels (hn : 0 < n) (hd : 2 ≤ d) (hr : (sphere n c).IsRidge (2*d-1) R) :
    ((sphere n c).incidentFacets (2*d-1) R).encard = 2 := by
  rw [isRidge_iff] at hr
  obtain ⟨_, F, hF, hs⟩ := (mem_sphere hn).mp hr.1
  have hnot : ¬ F ⊆ R := fun h => by
    have := card_le_card h
    rw [hF.card, hr.2] at this
    omega
  obtain ⟨v, hv, he⟩ := not_subset.mp hnot
  have eq : R = F.erase v := eq_of_subset_of_card_le
    (fun _ hu => mem_erase.mpr ⟨ne_of_mem_of_not_mem hu he, hs hu⟩)
    (by rw [card_erase_of_mem hv, hF.card, hr.2])
  obtain ⟨A, B, hne, ha⟩ := delete_panel hF hv
  have hab : (sphere n c).incidentFacets (2*d-1) R = {A, B} := by
    ext G
    rw [mem_incidentFacets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← ha, Incident, top_iff hn hd, eq, show 2*d-1+1 = 2*d by omega]
    tauto
  rw [hab, Set.encard_pair hne]

theorem closed_weak (hn : 0 < n) (hd : 2 ≤ d) (c : Cell d → Prop) :
    (sphere n c).IsClosedWeakPseudomanifold (2*d-1) := by
  rw [isClosedWeakPseudomanifold_iff, isWeakPseudomanifold_iff]
  refine ⟨⟨(shellable hd hn c).isPure, fun _ hr => (two_panels hn hd hr).le⟩,
    pseudomanifoldBoundary_eq_bot_iff.mpr ?_⟩
  intro R hR
  rw [isBoundaryRidge_iff] at hR
  have h := hR.2
  rw [two_panels hn hd hR.1] at h
  exact (by decide : (2 : ENat) ≠ 1) h

theorem nonempty (hn : 0 < n) (hd : 2 ≤ d) (c : Cell d → Prop) :
    sphere n c ≠ ⊥ := by
  let x : Cell d := fun _ => 0
  have hb : Box n x := by intro i; simp [x, hn.le]
  have hi : Inside n x := hb.block (by simp [x, total]; nlinarith)
  let i : Fin d := ⟨0, by omega⟩
  have hr : Rim n x i true := .inl ⟨hi, by simp [x, End]⟩
  have hp : {ap (-1)} ∈ sphere n c := generated_iff.mpr
    ⟨singleton_nonempty _, _, .inr hr.cap, singleton_subset_iff.mpr (mem_insert_self _ _)⟩
  intro he
  rw [he] at hp
  exact hp

/-- Theorem 1.1 of arXiv:2305.03186 together with the sphere assertion
for the modified join. The path on each axis has `n + 2` vertices. -/
theorem shellable_sphere (hn : 0 < n) (hd : 2 ≤ d) (c : Cell d → Prop) :
    (sphere n c).IsShellable (2*d-1) ∧ (sphere n c).IsCombinatorialSphere (2*d-1) :=
  ⟨shellable hd hn c, IsShellable.isCombinatorialSphere_of_isClosedWeakPseudomanifold
    (by omega) (nonempty hn hd c) (shellable hd hn c) (closed_weak hn hd c)⟩

end TopComb.NSWSpheres
