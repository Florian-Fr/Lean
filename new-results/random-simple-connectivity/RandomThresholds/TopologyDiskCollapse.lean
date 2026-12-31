import RandomThresholds.TopologyTreePaths
import RandomThresholds.TopologySurfaceEuler
import RandomThresholds.TopologyParity

/-! Actual dual-tree collapse of finite triangle complexes with every
edge of degree at most two. The connected punctured sphere case is a
genuine nullity theorem, not an assumed puncture classification. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

/-- A path in a graph either survives deletion of one vertex, or first
reaches that vertex along a surviving prefix. -/
theorem reach_delete_or_boundary {A : Type*} (R : A → A → Prop) (f : A)
    (a : {x : A // x ≠ f}) {b : A} (h : Relation.ReflTransGen R a.1 b) :
    (∃ b' : {x : A // x ≠ f}, b'.1 = b ∧
      Relation.ReflTransGen (fun x y : {x : A // x ≠ f} => R x.1 y.1) a b') ∨
    (∃ c : {x : A // x ≠ f},
      Relation.ReflTransGen (fun x y : {x : A // x ≠ f} => R x.1 y.1) a c ∧ R c.1 f) := by
  induction h with
  | refl => exact Or.inl ⟨a,rfl,.refl⟩
  | @tail x y _ hstep ih =>
    rcases ih with ⟨x',hx',hpath⟩ | hb
    · by_cases hy : y = f
      · exact Or.inr ⟨x',hpath,by rwa [hx',← hy]⟩
      · exact Or.inl ⟨⟨y,hy⟩,rfl,hpath.tail (by simpa [hx'] using hstep)⟩
    · exact Or.inr hb

variable {V E F : Type*} (X : TriComplex V E F)

theorem faceAdj_symm {f g : F} (h : X.FaceAdj f g) : X.FaceAdj g f := by
  obtain ⟨e,hf,hg⟩ := h
  exact ⟨e,hg,hf⟩

theorem faceReach_symm {f g : F} (h : Relation.ReflTransGen X.FaceAdj f g) :
    Relation.ReflTransGen X.FaceAdj g f := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (X.faceAdj_symm hstep)).trans ih

theorem faceReach_of_eqv {f g : F} (h : Relation.EqvGen X.FaceAdj f g) :
    Relation.ReflTransGen X.FaceAdj f g := by
  induction h with
  | rel _ _ h => exact .single h
  | refl => exact .refl
  | symm _ _ _ ih => exact X.faceReach_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A triangle has a free side if the edge belongs to this triangle only. -/
def HasFreeSide (f : F) : Prop :=
  ∃ i : Fin 3, ∀ g j, (X.boundary g j).1 = (X.boundary f i).1 → g = f

/-- Every actual dual component has at least one free side. -/
def EveryComponentFree : Prop :=
  ∀ f : F, ∃ g : F, Relation.ReflTransGen X.FaceAdj f g ∧ X.HasFreeSide g

variable [Fintype F]

theorem freeSide_of_incident_degree_one (e : E) (f : F) (hi : X.incident e f)
    (hd : X.degree e = 1) : X.HasFreeSide f := by
  classical
  obtain ⟨i,hi⟩ := hi
  refine ⟨i,?_⟩
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hd
  have hf : f ∈ Finset.univ.filter (fun k => X.incident e k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ f,⟨i,hi⟩⟩
  rw [hg,Finset.mem_singleton] at hf
  intro t j hj
  have ht : t ∈ Finset.univ.filter (fun k => X.incident e k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ t,⟨j,hj.trans hi⟩⟩
  rw [hg,Finset.mem_singleton] at ht
  exact ht.trans hf.symm

/-- If an actual edge meets two distinct faces and has degree at most
two, those exhaust its incident faces. -/
theorem incident_only_two (e : E) (f g : F) (hne : f ≠ g)
    (hf : X.incident e f) (hg : X.incident e g) (hd : X.degree e ≤ 2) :
    ∀ k, X.incident e k → k = f ∨ k = g := by
  classical
  let s := Finset.univ.filter (fun k => X.incident e k)
  have hsub : ({f,g} : Finset F) ⊆ s := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
  have heq : ({f,g} : Finset F) = s := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_pair hne]; exact hd)
  intro k hk
  have hm : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
  rw [← heq,Finset.mem_insert,Finset.mem_singleton] at hm
  exact hm

namespace FreePair

variable {X} (p : X.FreePair)

theorem collapse_incident_iff (e : p.EKeep) (f : p.FKeep) :
    p.collapse.incident e f ↔ X.incident e.1 f.1 := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Subtype.ext hi⟩

theorem collapse_faceAdj_iff (f g : p.FKeep) :
    p.collapse.FaceAdj f g ↔ X.FaceAdj f.1 g.1 := by
  constructor
  · rintro ⟨e,hf,hg⟩
    exact ⟨e.1,(p.collapse_incident_iff e f).mp hf,(p.collapse_incident_iff e g).mp hg⟩
  · rintro ⟨e,hf,hg⟩
    have he : e ≠ p.removedEdge := by
      intro h
      obtain ⟨i,hi⟩ := hf
      exact f.2 (p.free f.1 i (hi.trans h))
    exact ⟨⟨e,he⟩,(p.collapse_incident_iff _ _).mpr hf,(p.collapse_incident_iff _ _).mpr hg⟩

theorem collapse_reach_iff (f g : p.FKeep) :
    Relation.ReflTransGen p.collapse.FaceAdj f g ↔
      Relation.ReflTransGen (fun f g : p.FKeep => X.FaceAdj f.1 g.1) f g := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ((p.collapse_faceAdj_iff _ _).mp hstep)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ((p.collapse_faceAdj_iff _ _).mpr hstep)

theorem collapse_degree_le [Fintype p.FKeep] (e : p.EKeep) :
    p.collapse.degree e ≤ X.degree e.1 := by
  classical
  let s := Finset.univ.filter (fun f : p.FKeep => p.collapse.incident e f)
  let t := Finset.univ.filter (fun f : F => X.incident e.1 f)
  have hmap : s.image Subtype.val ⊆ t := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(p.collapse_incident_iff e g).mp (Finset.mem_filter.mp hg).2⟩
  have hh := Finset.card_le_card hmap
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
  exact hh

/-- If a remaining face meets the removed face along an actual edge,
that edge survives and becomes free when degrees were at most two. -/
theorem neighboring_face_free (hd : ∀ e : E, X.degree e ≤ 2) (g : p.FKeep)
    (h : X.FaceAdj g.1 p.face) : p.collapse.HasFreeSide g := by
  obtain ⟨e,hg,hf⟩ := h
  obtain ⟨i,hi⟩ := hg
  have he : e ≠ p.removedEdge := fun he => g.2 (p.free g.1 i (hi.trans he))
  refine ⟨i,?_⟩
  intro t j ht
  have hte : (X.boundary t.1 j).1 = e := (congrArg Subtype.val ht).trans hi
  have hinc : X.incident e t.1 := ⟨j,hte⟩
  rcases X.incident_only_two e g.1 p.face g.2 ⟨i,hi⟩ hf (hd e) t.1 hinc with h | h
  · exact Subtype.ext h
  · exact (t.2 h).elim

theorem surviving_free_side (g : p.FKeep) (h : X.HasFreeSide g.1) :
    p.collapse.HasFreeSide g := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun t j ht => Subtype.ext (hi t.1 j (congrArg Subtype.val ht))⟩

/-- Simultaneously preserving the actual free-component property after
deleting one free pair; any component cut off by the deletion has a
new free edge along the deleted triangle. -/
theorem collapse_everyComponentFree (hd : ∀ e : E, X.degree e ≤ 2)
    (hf : X.EveryComponentFree) : p.collapse.EveryComponentFree := by
  intro g
  obtain ⟨k,hreach,hfree⟩ := hf g.1
  rcases reach_delete_or_boundary X.FaceAdj p.face g hreach with ⟨k',hk',hpath⟩ | ⟨k',hpath,hadj⟩
  · exact ⟨k',(p.collapse_reach_iff _ _).mpr hpath,p.surviving_free_side k' (hk'.symm ▸ hfree)⟩
  · exact ⟨k',(p.collapse_reach_iff _ _).mpr hpath,p.neighboring_face_free hd k' hadj⟩

theorem collapse_connected (hc : X.GraphConnected) : p.collapse.GraphConnected := by
  intro u v
  obtain ⟨w,hw⟩ := hc u v
  obtain ⟨q,hq⟩ := Quotient.exists_rep (p.retraction.mapClass (WordClass.mk hw))
  exact ⟨q.1,q.2⟩

theorem collapse_chi [Fintype V] [Fintype E] [Fintype p.EKeep] [Fintype p.FKeep] :
    p.collapse.chi = X.chi := by
  classical
  have he := Fintype.card_subtype_compl (fun e : E => e = p.removedEdge)
  have hf := Fintype.card_subtype_compl (fun f : F => f = p.face)
  have heone : Fintype.card {e : E // e = p.removedEdge} = 1 := Fintype.card_unique
  have hfone : Fintype.card {f : F // f = p.face} = 1 := Fintype.card_unique
  rw [heone] at he
  rw [hfone] at hf
  change Fintype.card p.EKeep = Fintype.card E - 1 at he
  change Fintype.card p.FKeep = Fintype.card F - 1 at hf
  have hepos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨p.removedEdge⟩
  have hfpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨p.face⟩
  simp only [chi]
  omega


end FreePair

/-- A connected finite weak triangular cell complex with Euler
characteristic one and a free edge in each actual dual component
collapses to a tree, hence its actual based group is trivial. -/
theorem weak_chi_one_trivial {V₀ : Type*} [Fintype V₀] :
    ∀ (n : ℕ) {E₀ F₀ : Type*} [Fintype E₀] [Fintype F₀]
      (Y : TriComplex V₀ E₀ F₀), Fintype.card F₀ = n →
      Y.GraphConnected → Y.chi = 1 → (∀ e, Y.degree e ≤ 2) →
      Y.EveryComponentFree → ∀ a : V₀, Subsingleton (Y.EdgeLoopClass a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E₀ F₀ instE instF Y hn hc hχ hd hf a
    classical
    by_cases hz : n = 0
    · have h0 : Fintype.card F₀ = 0 := hn.trans hz
      have hEmpty : IsEmpty F₀ := Fintype.card_eq_zero_iff.mp h0
      exact Y.graph_chi_one_trivial hc hχ a
    · have hne : Nonempty F₀ := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨f⟩ := hne
      obtain ⟨g,_,i,hi⟩ := hf f
      let p : Y.FreePair := ⟨g,i,hi⟩
      have hcard : Fintype.card p.FKeep = n-1 := by
        have h := Fintype.card_subtype_compl (fun f : F₀ => f = p.face)
        have h1 : Fintype.card {f : F₀ // f = p.face} = 1 := Fintype.card_unique
        rw [h1,hn] at h
        exact h
      have hless : n-1 < n := by omega
      have hc' := p.collapse_connected hc
      have hχ' := p.collapse_chi.trans hχ
      have hd' (e : p.EKeep) : p.collapse.degree e ≤ 2 := (p.collapse_degree_le e).trans (hd e.1)
      have hf' := p.collapse_everyComponentFree hd hf
      have hsub := ih _ hless p.collapse hcard hc' hχ' hd' hf' a
      exact (p.collapseLoopEquiv a).injective.subsingleton

/-- After genuine restriction deleting a face, all surviving dual
adjacencies are exactly the original adjacencies of retained faces. -/
theorem restrict_faceAdj_iff (P : Set F) (f g : P) :
    (X.restrictFaces P).FaceAdj f g ↔ X.FaceAdj f.1 g.1 := Iff.rfl

theorem restrict_degree_le (P : Set F) [Fintype P] (e : E) :
    (X.restrictFaces P).degree e ≤ X.degree e := by
  classical
  let s := Finset.univ.filter (fun f : P => (X.restrictFaces P).incident e f)
  let t := Finset.univ.filter (fun f : F => X.incident e f)
  have hmap : s.image Subtype.val ⊆ t := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hg).2⟩
  have hh := Finset.card_le_card hmap
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
  exact hh

/-- Deleting one face of a dual-connected complex of degree at most two
leaves a free side in each surviving dual component. -/
theorem deleteFace_everyComponentFree (f : F)
    (hc : X.DualConnected) (hd : ∀ e : E, X.degree e ≤ 2) :
    (X.restrictFaces {g | g ≠ f}).EveryComponentFree := by
  intro g
  have hreach := X.faceReach_of_eqv (hc.2 g.1 f)
  rcases reach_delete_or_boundary X.FaceAdj f g hreach with ⟨k,hk,_⟩ | ⟨k,hpath,hadj⟩
  · exact (k.2 hk).elim
  · refine ⟨k,hpath,?_⟩
    obtain ⟨e,hk,hf⟩ := hadj
    obtain ⟨i,hi⟩ := hk
    refine ⟨i,?_⟩
    intro t j ht
    have hte : (X.boundary t.1 j).1 = e := ht.trans hi
    rcases X.incident_only_two e k.1 f k.2 ⟨i,hi⟩ hf (hd e) t.1 ⟨j,hte⟩ with h | h
    · exact Subtype.ext h
    · exact (t.2 h).elim

/-- Deleting one actual face from a graph- and dual-connected closed
degree-two triangular sphere leaves a simply connected word group.
This is proved by an actual sequence of free edge/face collapses, not
by assuming the topological type of the puncture. -/
theorem punctured_sphere_trivial [Fintype V] [Fintype E]
    (hc : X.GraphConnected) (hdual : X.DualConnected) (hd : ∀ e : E, X.degree e ≤ 2)
    (hχ : X.chi = 2) (f : F) (a : V) :
    Subsingleton ((X.restrictFaces {g | g ≠ f}).EdgeLoopClass a) := by
  classical
  let Y := X.restrictFaces {g | g ≠ f}
  have hcard : Fintype.card {g : F // g ≠ f} = Fintype.card F - 1 := by
    have h := Fintype.card_subtype_compl (fun g : F => g = f)
    have h1 : Fintype.card {g : F // g = f} = 1 := Fintype.card_unique
    rw [h1] at h
    exact h
  have hχ' : Y.chi = 1 := by
    have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨f⟩
    unfold Y
    simp only [chi] at hχ ⊢
    rw [show Fintype.card (↑({g | g ≠ f} : Set F)) = Fintype.card F - 1 from hcard]
    omega
  have hc' : Y.GraphConnected := by
    intro u v
    obtain ⟨w,hw⟩ := hc u v
    exact ⟨w,(X.restrict_walk_iff _).mpr hw⟩
  have hd' : ∀ e : E, Y.degree e ≤ 2 := fun e => (X.restrict_degree_le _ e).trans (hd e)
  have hf := X.deleteFace_everyComponentFree f hdual hd
  exact weak_chi_one_trivial _ Y rfl hc' hχ' hd' hf a

end TriComplex
end RandomThresholds
