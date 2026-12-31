import RandomThresholds.TopologyHalfContourCount

/-! Exact vertex/level incidence of the genuine half-level fan.
Every old vertex has one label, every contour vertex two labels. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)

noncomputable def halfFanVertexLevels : X.HalfFanV r k i → Finset ℕ
  | .inl v => {X.vertexSlab r k i v}
  | .inr (.inl e) => {X.vertexSlab r k i (X.endpoint e.1 false),X.vertexSlab r k i (X.endpoint e.1 true)}
  | .inr (.inr f) => Finset.univ.image (fun j : Fin 3 => X.vertexSlab r k i (X.corner f.1 j))

include hc in
theorem halfAffected_labels_card (f : X.HalfAffected r k i) :
    (X.halfFanVertexLevels r k i (.inr (.inr f))).card = 2 := by
  classical
  let d (j : Fin 3) := X.vertexSlab r k i (X.corner f.1 j)
  have h01 := X.corner_slab_close hc r k i f.1 0
  have h12 := X.corner_slab_close hc r k i f.1 1
  have h20 := X.corner_slab_close hc r k i f.1 2
  change d 0 ≤ d 1 + 1 ∧ d 1 ≤ d 0 + 1 at h01
  change d 1 ≤ d 2 + 1 ∧ d 2 ≤ d 1 + 1 at h12
  change d 2 ≤ d 0 + 1 ∧ d 0 ≤ d 2 + 1 at h20
  obtain ⟨j,hj⟩ := f.2.resolve_left (by simp)
  have H := (X.corner_cross_iff r k i f.1 j).mp hj
  have hne : d 0 ≠ d 1 ∨ d 1 ≠ d 2 ∨ d 2 ≠ d 0 := by
    fin_cases j
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr H)
  have hs : (Finset.univ.image d : Finset ℕ) = {d 0,d 1,d 2} := by
    ext a
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (h|h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
  change (Finset.univ.image d).card = 2
  rw [hs]
  by_cases h : d 0=d 1
  · have h' : d 1 ≠ d 2 := by omega
    rw [h,Finset.insert_idem,Finset.card_pair h']
  · by_cases h' : d 1=d 2
    · rw [h']
      have H : ({d 0,d 2,d 2} : Finset ℕ) = {d 0,d 2} := by ext a; simp
      rw [H,Finset.card_pair (by omega)]
    · have he : d 2=d 0 := by omega
      rw [he]
      have H : ({d 0,d 1,d 0} : Finset ℕ) = {d 0,d 1} := by ext a; simp; tauto
      rw [H,Finset.card_pair h]

theorem halfMid_labels_card (e : X.HalfMid r k i) :
    (X.halfFanVertexLevels r k i (.inr (.inl e))).card = 2 := by
  exact Finset.card_pair e.2

/-- Slab labels of an actual corner on a genuine fan triangle. -/
theorem halfFan_label_mem (f : X.HalfFanF r k i) (j : Fin 3) :
    X.halfFanFaceSlab r k i f ∈
      X.halfFanVertexLevels r k i ((X.halfFan r k i).corner f j) := by
  classical
  let Q := X.halfSlabEdges r k i
  rcases f with f|⟨f,p⟩
  · change X.halfFanFaceSlab r k i (.inl f) ∈ X.halfFanVertexLevels r k i (.inl (X.corner f.1 j))
    exact Finset.mem_singleton.mpr (X.halfFanFaceSlab_old_corner r k i (.inl f) j _ rfl)
  · have h0 : (X.halfFan r k i).corner (.inr ⟨f,p⟩) 0 = X.fanRoleVertex Q ∅ f p :=
      X.fanSegment_start Q ∅ f p
    have h1 : (X.halfFan r k i).corner (.inr ⟨f,p⟩) 1 =
        X.fanRoleVertex Q ∅ f (X.fanNext Q ∅ f p) := rfl
    have h2 : (X.halfFan r k i).corner (.inr ⟨f,p⟩) 2 = Sum.inr (Sum.inr f) := rfl
    rcases p with p|p
    · fin_cases j
      · have H : (X.halfFan r k i).corner (.inr ⟨f,.inl p⟩) 0 = Sum.inl (X.corner f.1 p) := h0
        change X.halfFanFaceSlab r k i (.inr ⟨f,.inl p⟩) ∈ X.halfFanVertexLevels r k i ((X.halfFan r k i).corner (.inr ⟨f,.inl p⟩) 0)
        rw [H]
        exact Finset.mem_singleton.mpr rfl
      · by_cases hq : (X.boundary f.1 p).1 ∈ Q
        · change X.vertexSlab r k i (X.corner f.1 p) ∈
            X.halfFanVertexLevels r k i (X.fanRoleVertex Q ∅ f (X.fanNext Q ∅ f (.inl p)))
          rw [show X.fanNext Q ∅ f (.inl p)=.inr ⟨p,hq⟩ by simp [fanNext,hq]]
          change X.vertexSlab r k i (X.corner f.1 p) ∈
            {X.vertexSlab r k i (X.endpoint (X.boundary f.1 p).1 false),
              X.vertexSlab r k i (X.endpoint (X.boundary f.1 p).1 true)}
          rcases he : X.boundary f.1 p with ⟨e,b⟩
          change X.vertexSlab r k i (X.start (X.boundary f.1 p)) ∈ _
          rw [he]
          cases b <;> simp [start]
        · have H : (X.halfFan r k i).corner (.inr ⟨f,.inl p⟩) 1 = Sum.inl (X.corner f.1 (p+1)) := by
            exact h1.trans (by simp [fanNext,hq,fanRoleVertex,corner])
          change X.halfFanFaceSlab r k i (.inr ⟨f,.inl p⟩) ∈
            X.halfFanVertexLevels r k i ((X.halfFan r k i).corner (.inr ⟨f,.inl p⟩) 1)
          rw [H]
          exact Finset.mem_singleton.mpr (X.halfFanFaceSlab_old_corner r k i (.inr ⟨f,.inl p⟩) 1 _ H)
      · exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
    · fin_cases j
      · change X.vertexSlab r k i (X.corner f.1 (p.1+1)) ∈
          {X.vertexSlab r k i (X.endpoint (X.boundary f.1 p.1).1 false),
            X.vertexSlab r k i (X.endpoint (X.boundary f.1 p.1).1 true)}
        rw [← X.corner_finish_eq_next]
        rcases he : X.boundary f.1 p.1 with ⟨e,b⟩
        cases b <;> simp [finish,start,Dart.rev]
      · exact Finset.mem_singleton.mpr rfl
      · exact Finset.mem_image.mpr ⟨p.1+1,Finset.mem_univ _,rfl⟩

variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
/-- Conversely each listed label really occurs at a triangle corner. -/
theorem halfFan_label_exists
    (he : ∀ e : E, ∃ f j, (X.boundary f j).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (v : X.HalfFanV r k i) (s : ℕ) (hs : s ∈ X.halfFanVertexLevels r k i v) :
    ∃ f : X.HalfFanF r k i, ∃ j : Fin 3,
      (X.halfFan r k i).corner f j = v ∧ X.halfFanFaceSlab r k i f = s := by
  classical
  let Q := X.halfSlabEdges r k i
  rcases v with v|(e|f)
  · obtain ⟨e,b,hb⟩ := X.fan_every_vertex Q ∅ hv (Sum.inl v)
    obtain ⟨f,j,hj⟩ := X.fan_every_edge Q ∅ he e
    obtain ⟨l,hl⟩ := (X.halfFan r k i).endpoint_incident_is_corner e b f ⟨j,hj⟩
    exact ⟨f,l,hl.trans hb,(X.halfFanFaceSlab_old_corner r k i f l v (hl.trans hb)).trans
      (Finset.mem_singleton.mp hs).symm⟩
  · obtain ⟨f,j,hj⟩ := he e.1
    have hQ : (X.boundary f j).1 ∈ Q := hj ▸ e.2
    let a : X.HalfAffected r k i := ⟨f,Or.inr ⟨j,hQ⟩⟩
    let p : {t : Fin 3 // (X.boundary a.1 t).1 ∈ Q} := ⟨j,hQ⟩
    have h0 : (X.halfFan r k i).corner (.inr ⟨a,.inr p⟩) 0 = Sum.inr (Sum.inl e) :=
      congrArg Sum.inr (congrArg Sum.inl (Subtype.ext hj))
    have h1 : (X.halfFan r k i).corner (.inr ⟨a,.inl j⟩) 1 = Sum.inr (Sum.inl e) := by
      change X.fanRoleVertex Q ∅ a (X.fanNext Q ∅ a (.inl j)) = _
      rw [show X.fanNext Q ∅ a (.inl j) = .inr p by simp [fanNext,a,hQ,p]]
      exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext hj))
    have hb : s = X.vertexSlab r k i (X.endpoint e.1 false) ∨
        s = X.vertexSlab r k i (X.endpoint e.1 true) := by simpa [halfFanVertexLevels] using hs
    rcases hb with hb|hb
    · by_cases h : (X.boundary f j).2 = false
      · refine ⟨.inr ⟨a,.inl j⟩,1,h1,?_⟩
        change X.vertexSlab r k i (X.start (X.boundary f j)) = s
        simp only [start,hj,h,hb]
      · have h' : (!(X.boundary f j).2) = false := by cases H : (X.boundary f j).2 <;> simp_all
        refine ⟨.inr ⟨a,.inr p⟩,0,h0,?_⟩
        change X.vertexSlab r k i (X.corner f (j+1)) = s
        rw [← X.corner_finish_eq_next]
        simp only [finish,start,Dart.rev,hj,h',hb]
    · by_cases h : (X.boundary f j).2 = true
      · refine ⟨.inr ⟨a,.inl j⟩,1,h1,?_⟩
        change X.vertexSlab r k i (X.start (X.boundary f j)) = s
        simp only [start,hj,h,hb]
      · have h' : (!(X.boundary f j).2) = true := by cases H : (X.boundary f j).2 <;> simp_all
        refine ⟨.inr ⟨a,.inr p⟩,0,h0,?_⟩
        change X.vertexSlab r k i (X.corner f (j+1)) = s
        rw [← X.corner_finish_eq_next]
        simp only [finish,start,Dart.rev,hj,h',hb]
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hs
    exact ⟨.inr ⟨f,.inl j⟩,2,rfl,hj⟩

end TriComplex
end RandomThresholds
