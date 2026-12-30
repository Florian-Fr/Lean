module

public import TopComb.ShellableCount.Tape

/-!
# Recovering a sphere up to relabeling

For a sphere on the labels below `N`, every label has an occurrence at some
facet. The local identifications send each such occurrence to the same label
in every reading of a given word, up to a single permutation of the label set.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.SphereReconstruction

namespace TopComb.ShellableCount

variable {D M N : ℕ} {K L : PreAbstractSimplicialComplex ℕ}

/-- Realization of a word by a facet graph of the given complex. -/
def Describes (K : PreAbstractSimplicialComplex ℕ) (D : ℕ) (f : Tape (D+1) M) :=
  ∃ A : Net (Facet K D) (D+1), A.face = Subtype.val ∧ Nonempty (A.Reading f)

theorem facets_finite (hK : K ∈ spheres D N) : Finite (Facet K D) := by
  have h : {s : Finset ℕ | s ∈ K ∧ s.card = D+1}.Finite :=
    (finite_toSet (range N).powerset).subset fun _ ht => mem_powerset.mpr (subset_labels hK ht.1)
  exact h.to_subtype

/-- Every sphere with at most `M` facets admits a word of length `M`. -/
theorem exists_description (hd : 0 < D) (hK : K ∈ spheres D N) (hm : K.faceCount D ≤ M) :
    ∃ f : Tape (D+1) M, Describes K D f := by
  obtain ⟨t,ht⟩ := exists_mem_of_ne_bot hK.2.1.ne_bot
  obtain ⟨s,hs,_,hc⟩ := hK.1.isPure.exists_coface ht
  have : Nonempty (Facet K D) := ⟨⟨s,hs,hc⟩⟩
  have : Finite (Facet K D) := facets_finite hK
  have he := FaceNumbers.isEulerianSphere_of_isCombinatorialSphere hK.2.1
  have htwo : TwoFacets K D := by
    intro v R hR hcard
    exact Rigidity.encard_incidentFacets_of_isEulerianSphere he
      ((K.isRelLowerSet_faces v.property.1).2 hR (card_pos.mp (by omega))) hcard
  obtain ⟨r,hr⟩ := exists_shells hK.1 SimpleGraph.Iso.refl
  obtain ⟨A,ha⟩ := Net.exists_net (Nat.succ_pos D) (htwo.isFacetGraph SimpleGraph.Iso.refl) hr
  have hbound : Nat.card (Facet K D) ≤ M := by
    rw [faceCount_def, ← Nat.card_coe_set_eq] at hm
    exact hm
  obtain ⟨f,hf⟩ := A.exists_reading hbound
  exact ⟨f,A,ha,hf⟩

private theorem occur {A : Net (Facet K D) (D+1)} (hK : K ∈ spheres D N)
    (ha : A.face = Subtype.val) (x : Fin N) :
    ∃ v i, A.lab v i = x.val := by
  obtain ⟨s,hs,hsub,hc⟩ := hK.1.isPure.exists_coface ((hK.2.2 x.val).mpr x.isLt)
  refine ⟨⟨s,hs,hc⟩,(A.onto _ _).mp ?_⟩
  rw [ha]
  exact singleton_subset_iff.mp hsub

private theorem label_lt {A : Net (Facet K D) (D+1)} (hK : K ∈ spheres D N)
    (ha : A.face = Subtype.val) (v : Facet K D) (i : Fin (D+1)) : A.lab v i < N := by
  have hv := A.mem_lab v i
  rw [ha] at hv
  exact mem_range.mp (subset_labels hK v.property.1 hv)

private theorem map_of_facets {g : ℕ → ℕ} (hK : K ∈ spheres D N) (hL : L ∈ spheres D N)
    (q : Facet K D ≃ Facet L D) (he : ∀ v, v.val.image g = (q v).val) : K.map g = L := by
  apply PreAbstractSimplicialComplex.ext
  ext t
  change t ∈ K.map g ↔ t ∈ L
  constructor
  · intro ht
    obtain ⟨s,hs,rfl⟩ := mem_map_iff.mp ht
    obtain ⟨v,hv,hsub,hc⟩ := hK.1.isPure.exists_coface hs
    let u : Facet K D := ⟨v,hv,hc⟩
    refine (L.isRelLowerSet_faces (q u).property.1).2 ?_
      ((K.isRelLowerSet_faces hs).1.image g)
    rw [← he]
    exact image_mono g hsub
  · intro ht
    obtain ⟨w,hw,hsub,hc⟩ := hL.1.isPure.exists_coface ht
    obtain ⟨v,hv⟩ := q.surjective ⟨w,hw,hc⟩
    have hmem : v.val.image g ∈ K.map g := mem_map_iff.mpr ⟨_,v.property.1,rfl⟩
    rw [he,hv] at hmem
    exact ((K.map g).isRelLowerSet_faces hmem).2 hsub (L.isRelLowerSet_faces ht).1

/-- A common word forces an isomorphism by a permutation of the first `N` labels. -/
theorem Describes.relabel {f : Tape (D+1) M} (hk : Describes K D f)
    (hl : Describes L D f) (hK : K ∈ spheres D N) (hL : L ∈ spheres D N) :
    ∃ e : Equiv.Perm (Fin N),
      K.map (fun i : ℕ => if h : i < N then (e ⟨i,h⟩).val else i) = L := by
  classical
  obtain ⟨A,ha,⟨a⟩⟩ := hk
  obtain ⟨B,hb,⟨b⟩⟩ := hl
  have : Finite (Facet K D) := facets_finite hK
  obtain ⟨q,hq⟩ := a.sync b
  choose v i hv using occur hK ha
  let g (x : Fin N) : Fin N :=
    ⟨B.lab (q (v x)) (i x), label_lt hL hb _ _⟩
  have hg (x : Fin N) (w j) (h : A.lab w j = x.val) :
      (g x).val = B.lab (q w) j :=
    hq.agrees (v x) w (i x) j ((hv x).trans h.symm)
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨u,j,hj⟩ := occur hL hb y
    obtain ⟨w,rfl⟩ := q.surjective u
    exact ⟨⟨A.lab w j,label_lt hK ha _ _⟩,Fin.ext ((hg _ w j rfl).trans hj)⟩
  let e := Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hs)
  let r (x : ℕ) := if h : x < N then (e ⟨x,h⟩).val else x
  have hr (w j) : r (A.lab w j) = B.lab (q w) j := by
    unfold r
    rw [dite_eq_left (label_lt hK ha _ _)]
    exact hg _ w j rfl
  refine ⟨e,map_of_facets (g := r) hK hL q ?_⟩
  intro w
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨j,rfl⟩ := (A.onto w x).mp (by rwa [ha])
    rw [hr]
    have hw := B.mem_lab (q w) j
    rwa [hb] at hw
  · intro hy
    obtain ⟨j,rfl⟩ := (B.onto (q w) y).mp (by rwa [hb])
    have hw := A.mem_lab w j
    rw [ha] at hw
    exact mem_image.mpr ⟨_,hw,hr w j⟩

end TopComb.ShellableCount
