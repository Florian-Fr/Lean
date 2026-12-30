module

public import TopComb.DenseBipartite.FineCover

@[expose] public section

/-!
# The Radon bound in terms of the Euler genus

For a finite connected closed two-dimensional pseudomanifold whose dual graph is connected, the
first mod-`2` Betti number is the Euler genus `2 - χ` (`beta_one_euler`); the dual graph of a
triangulated closed surface is connected (`dualConnected_of_links`).

* `HasFineEulerTriangulations X g`: `X` has arbitrarily fine finite triangulations by closed
  surfaces of Euler genus at most `g`.
* `radonFree_sqrt_bound_eulerGenus`: for a connected metric space with such triangulations, the
  square-root Radon bound `|P| < (B + 1) · radonThreshold B g` of
  `TopComb.DenseBipartite.radonFree_sqrt_bound_of_gram` with the Euler genus `g`.
-/

noncomputable section
open Finset Finsupp
open scoped Classical BigOperators
namespace TopComb.DenseBipartite.EulerGenus
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
variable {W : Type*} [DecidableEq W] [Fintype W]
variable (T : Set (Finset W))

instance instGradeAddCommGroup (q : ℕ) : AddCommGroup (chainGrade T q) := Submodule.addCommGroup _
instance instGradeModule (q : ℕ) : Module F (chainGrade T q) := inferInstance

/-- The faces of `T` with `q` vertices. -/
abbrev FacesAt (T : Set (Finset W)) (q : ℕ) := {s : Finset W // s∈T ∧ s.card=q}
noncomputable instance (q : ℕ) : Fintype (FacesAt T q) := Fintype.ofFinite _

/-- The coordinates of a chain of degree `q` on the faces with `q` vertices. -/
def gradeCoords (q : ℕ) : chainGrade T q→ₗ[F] (FacesAt T q→F) where
  toFun z s := z.val s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma gradeCoords_bijective (q : ℕ) : Function.Bijective (gradeCoords T q) := by
  constructor
  · intro x y h
    apply Subtype.ext
    ext s
    by_cases hs : s∈T ∧ s.card=q
    · exact congrFun h ⟨s,hs⟩
    · exact (x.property s hs).trans (y.property s hs).symm
  · intro c
    let z := ∑ s : FacesAt T q, c s • e s.val
    have hz : z∈chainGrade T q := by
      apply (chainGrade T q).sum_mem
      intro s _
      exact (chainGrade T q).smul_mem _ (chainGrade_e T q _ s.property.1 s.property.2)
    refine ⟨⟨z,hz⟩,?_⟩
    funext s
    change z s.val=c s
    simp only [z,Finsupp.finsetSum_apply,Finsupp.smul_apply,e,Finsupp.single_apply,smul_eq_mul]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hne
      have ht : t.val≠s.val := fun h=>hne (Subtype.ext h)
      simp [ht]
    · simp

theorem finrank_grade (q : ℕ) :
    Module.finrank F (chainGrade T q)=Fintype.card (FacesAt T q) := by
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective (gradeCoords T q) (gradeCoords_bijective T
      q))]
  exact Module.finrank_fintype_fun_eq_card F

/-- The boundary restricted to the chains of degree `q + 1`. -/
def bdLinear (q : ℕ) : chainGrade T (q+1) →ₗ[F] BorelDiagonal.Chains W :=
  chainBd.domRestrict (chainGrade T (q+1))

end TopComb.DenseBipartite.EulerGenus

namespace TopComb.DenseBipartite.EulerGenus
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
variable {W : Type*} [DecidableEq W] [Fintype W]
variable (T : Set (Finset W))

lemma grade_expand (q : ℕ) (z : chainGrade T q) :
    z.val=∑ s : FacesAt T q,z.val s.val • e s.val := by
  let z' := ∑ s : FacesAt T q,z.val s.val • e s.val
  have hz' : z'∈chainGrade T q := by
    apply (chainGrade T q).sum_mem
    intro s _
    exact (chainGrade T q).smul_mem _ (chainGrade_e T q _ s.property.1 s.property.2)
  have h' : gradeCoords T q z = gradeCoords T q ⟨z',hz'⟩ := by
    funext s
    change z.val s.val=z' s.val
    simp only [z',Finsupp.finsetSum_apply,Finsupp.smul_apply,e,Finsupp.single_apply,smul_eq_mul]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hne
      have ht : t.val≠s.val := fun h=>hne (Subtype.ext h)
      simp [ht]
    · simp
  exact congrArg Subtype.val ((gradeCoords_bijective T q).1 h')

omit [Fintype W] in
lemma bdLinear_range (q : ℕ) : (bdLinear T (q+1)).range=boundaries T q := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

omit [Fintype W] in
lemma bdLinear_ker (q : ℕ) :
    (bdLinear T q).ker=(cycles T q).comap (chainGrade T (q+1)).subtype := by
  ext z
  constructor
  · intro h
    exact ⟨z.property,h⟩
  · intro h
    exact h.2

theorem finrank_range_add_cycles (q : ℕ) :
    Module.finrank F (bdLinear T q).range + Module.finrank F (cycles T q)=
      Fintype.card (FacesAt T (q+1)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (bdLinear T q)
  rw [bdLinear_ker] at h
  rw [(Submodule.comapSubtypeEquivOfLe (show cycles T q≤chainGrade T (q+1) from
      inf_le_left)).finrank_eq,
    finrank_grade] at h
  exact h

theorem homology_rank_sum (hT : ClosedFaces T) (q : ℕ) :
    Module.finrank F (Homology T q)+Module.finrank F (boundaries T q)=
      Module.finrank F (cycles T q) := by
  have h := (boundaryInCycles T q).finrank_quotient_add_finrank
  have he : Module.finrank F (boundaryInCycles T q)=Module.finrank F (boundaries T q) :=
    (Submodule.comapSubtypeEquivOfLe (boundaries_le_cycles T hT q)).finrank_eq
  rw [he] at h
  exact h

end TopComb.DenseBipartite.EulerGenus

namespace TopComb.DenseBipartite.EulerGenus
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
variable {W : Type*} [DecidableEq W] [Fintype W]
variable (T : Set (Finset W))

omit [Fintype W] in
lemma bd_singleton_face (s : FacesAt T 1) : chainBd (e s.val)=e ∅ := by
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp s.property.2
  rw [hv,chainBd_e]
  simp

theorem finrank_grade_zero (h0 : (∅ : Finset W)∈T) :
    Module.finrank F (chainGrade T 0)=1 := by
  rw [finrank_grade]
  let : Unique (FacesAt T 0) := ⟨⟨∅,h0,by simp⟩,fun x=>Subtype.ext (Finset.card_eq_zero.mp
      x.property.2)⟩
  exact Fintype.card_unique

omit [Fintype W] in
theorem bdZero_range (hT : ClosedFaces T) (hconn : TargetConnected T) :
    (bdLinear T 0).range=chainGrade T 0 := by
  obtain ⟨w0,hw0,_⟩ := hconn
  apply le_antisymm
  · rintro z ⟨x,rfl⟩
    exact bd_grade T hT 0 x.property
  · intro z hz
    let x : chainGrade T 1 := ⟨z ∅ • e {w0},
      (chainGrade T 1).smul_mem _ (chainGrade_e T 1 _ hw0 (by simp))⟩
    refine ⟨x,?_⟩
    change chainBd (z ∅ • e {w0})=z
    rw [map_smul,chainBd_e]
    simp only [sum_singleton,erase_singleton]
    ext t
    by_cases ht : t=∅
    · subst t; simp [e]
    · have hz0 := hz t (fun h=>ht (Finset.card_eq_zero.mp h.2))
      simp [e,ht,hz0]

theorem finrank_cycles_zero_add_one (hT : ClosedFaces T) (hconn : TargetConnected T) :
    Module.finrank F (cycles T 0)+1=Fintype.card (FacesAt T 1) := by
  have hconn' := hconn
  obtain ⟨w0,hw0,_⟩ := hconn'
  have he : (∅ : Finset W)∈T := hT {w0} hw0 ∅ (empty_subset _)
  have h := finrank_range_add_cycles T 0
  rw [bdZero_range T hT hconn,finrank_grade_zero T he,add_comm] at h
  exact h

theorem boundaries_zero_eq_cycles (hT : ClosedFaces T) (hconn : TargetConnected T) :
    boundaries T 0=cycles T 0 := by
  apply le_antisymm (boundaries_le_cycles T hT 0)
  intro z hz
  obtain ⟨w0,hw0,hpaths⟩ := hconn
  let z' : chainGrade T 1 := ⟨z,hz.1⟩
  have he := grade_expand T 1 z'
  change z=∑ s : FacesAt T 1,z s.val • e s.val at he
  have hzero : chainBd z=0 := hz.2
  have hsum : (∑ s : FacesAt T 1,z s.val)=0 := by
    conv_lhs at hzero => rw [he]
    simp only [map_sum,map_smul,bd_singleton_face] at hzero
    have h := congrArg (fun w : BorelDiagonal.Chains W=>w ∅) hzero
    simpa [Finsupp.finsetSum_apply,Finsupp.smul_apply,e] using h
  have hcomb : z=∑ s : FacesAt T 1,z s.val • (e s.val+e {w0}) := by
    rw [show (∑ s : FacesAt T 1,z s.val • (e s.val+e {w0}))=
      (∑ s : FacesAt T 1,z s.val • e s.val)+(∑ s : FacesAt T 1,z s.val) • e {w0} by
        simp only [smul_add,Finset.sum_add_distrib,Finset.sum_smul]]
    rw [hsum,zero_smul,add_zero]
    exact he
  rw [hcomb]
  apply (boundaries T 0).sum_mem
  intro s _
  apply (boundaries T 0).smul_mem
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp s.property.2
  have hvT : ({v} : Finset W)∈T := hv ▸ s.property.1
  obtain ⟨c,hc,hbd⟩ := chainPath_of_edgeWalk (hpaths v hvT)
  exact ⟨c,hc,by rw [hbd,hv]⟩

end TopComb.DenseBipartite.EulerGenus

namespace TopComb.DenseBipartite.EulerGenus
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
variable {W : Type*} [DecidableEq W] [Fintype W]
variable (T : Set (Finset W))

/-- The faces with three vertices that contain a given face with two vertices. -/
def ridgeFacets (s : FacesAt T 2) : Finset (FacesAt T 3) :=
  Finset.univ.filter (fun t=>s.val⊆t.val)

omit [Fintype W] in
lemma edge_triangle_coeff (s : FacesAt T 2) (t : FacesAt T 3) :
    chainBd (e t.val) s.val=if s.val⊆t.val then 1 else 0 := by
  rw [chainBd_e]
  simp only [Finsupp.finsetSum_apply,e,Finsupp.single_apply]
  split_ifs with h
  · have hc : (t.val\s.val).card=1 := by
      rw [Finset.card_sdiff_of_subset h,t.property.2,s.property.2]
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hc
    have hm : v∈t.val\s.val := hv.symm ▸ Finset.mem_singleton_self v
    have hv' := Finset.mem_sdiff.mp hm
    have hErase : t.val.erase v=s.val := by
      apply (Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨h,hv'.2⟩) _).symm
      rw [Finset.card_erase_of_mem hv'.1,t.property.2,s.property.2]
    rw [Finset.sum_eq_single v]
    · simp [hErase]
    · intro w hw hne
      have hneq : t.val.erase w≠s.val := by
        intro he
        have hws : w∉s.val := he ▸ Finset.notMem_erase w t.val
        have hwv := Finset.mem_sdiff.mpr ⟨hw,hws⟩
        rw [hv,Finset.mem_singleton] at hwv
        exact hne hwv
      simp [hneq]
    · exact fun hn=>False.elim (hn hv'.1)
  · apply Finset.sum_eq_zero
    intro v hv
    have hn : t.val.erase v≠s.val := fun he=>h (he ▸ Finset.erase_subset v t.val)
    simp [hn]

lemma top_boundary_coeff (z : chainGrade T 3) (s : FacesAt T 2) :
    chainBd z.val s.val=∑ t∈ridgeFacets T s,z.val t.val := by
  conv_lhs => rw [grade_expand T 3 z]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
    edge_triangle_coeff]
  unfold ridgeFacets
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp

/-- The dual adjacency graph on triangles. -/
def dualStep (x y : FacesAt T 3) : Prop :=
  x≠y ∧ ∃ s : FacesAt T 2,s.val⊆x.val ∧ s.val⊆y.val

/-- The dual graph on the faces with three vertices is connected. -/
def DualConnected : Prop :=
  ∃ t0 : FacesAt T 3,∀ t : FacesAt T 3,Relation.ReflTransGen (dualStep T) t t0

theorem topCycle_coeff_along_dual (hpair : ∀ s : FacesAt T 2,(ridgeFacets T s).card=2)
    (z : cycles T 2) {x y : FacesAt T 3} (h : dualStep T x y) :
    z.val x.val=z.val y.val := by
  obtain ⟨hne,s,hx,hy⟩ := h
  have hx' : x∈ridgeFacets T s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  have hy' : y∈ridgeFacets T s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  have hr : ridgeFacets T s={x,y} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hx' (Finset.singleton_subset_iff.mpr hy'))
    (by rw [hpair]; simp [hne])).symm
  have he := top_boundary_coeff T ⟨z.val,z.property.1⟩ s
  change chainBd z.val s.val = _ at he
  rw [cycle_bd, Finsupp.zero_apply,hr,Finset.sum_pair hne] at he
  have hzero := BorelDiagonal.sum_self_zmod2 (z.val y.val)
  linear_combination (norm := ring_nf) -he-hzero

theorem topCycle_constant (hpair : ∀ s : FacesAt T 2,(ridgeFacets T s).card=2)
    (z : cycles T 2) {x y : FacesAt T 3} (h : Relation.ReflTransGen (dualStep T) x y) :
    z.val x.val=z.val y.val := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (topCycle_coeff_along_dual T hpair z hstep)

end TopComb.DenseBipartite.EulerGenus

namespace TopComb.DenseBipartite.EulerGenus
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
variable {W : Type*} [DecidableEq W] [Fintype W]
variable (T : Set (Finset W))

theorem topCycle_finrank (hT : ClosedFaces T)
    (hpair : ∀ s : FacesAt T 2,(ridgeFacets T s).card=2)
    (hdual : DualConnected T) :
    Module.finrank F (cycles T 2)=1 := by
  obtain ⟨t0,hwalk⟩ := hdual
  let φ : cycles T 2→ₗ[F] F := (Finsupp.lapply t0.val).comp (cycles T 2).subtype
  have hinj : Function.Injective φ := by
    intro x y he
    apply Subtype.ext
    ext s
    by_cases hs : s∈T ∧ s.card=3
    · exact (topCycle_constant T hpair x (hwalk ⟨s,hs⟩)).trans
        (he.trans (topCycle_constant T hpair y (hwalk ⟨s,hs⟩)).symm)
    · exact (x.property.1 s hs).trans (y.property.1 s hs).symm
  have hup := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hup
  obtain ⟨z,hz⟩ := (gradeCoords_bijective T 3).2 (fun _=>1)
  have hclosed : chainBd z.val=0 := by
    ext s
    by_cases hs : s∈T ∧ s.card=2
    · rw [top_boundary_coeff T z ⟨s,hs⟩]
      have hcoeff : ∀ t : FacesAt T 3,z.val t.val=1 := congrFun hz
      simp only [hcoeff,Finset.sum_const,nsmul_eq_mul,Finsupp.zero_apply,hpair]
      decide
    · exact bd_grade T hT 2 z.property s hs
  let zc : cycles T 2 := ⟨z.val,z.property,hclosed⟩
  have hne : zc≠0 := by
    intro he
    have hh := congrArg (fun c : cycles T 2=>c.val t0.val) he
    have hcoeff : z.val t0.val=1 := congrFun hz t0
    change z.val t0.val=0 at hh
    rw [hcoeff] at hh
    exact one_ne_zero hh
  have hnon : Nontrivial (cycles T 2) := ⟨⟨zc,0,hne⟩⟩
  have hlo : 0<Module.finrank F (cycles T 2) := Module.finrank_pos_iff.mpr hnon
  omega

/-- For a finite connected closed two-dimensional pseudomanifold with
connected dual graph, the actual first mod-two Betti number is the
Euler genus 2 - chi. No surface classification or intersection form
is used for this identity. -/
theorem beta_one_euler (hT : ClosedFaces T) (hconn : TargetConnected T)
    (hpair : ∀ s : FacesAt T 2,(ridgeFacets T s).card=2)
    (hdual : DualConnected T) :
    (Module.finrank F (Homology T 1) : ℤ)=
      2+(Fintype.card (FacesAt T 2):ℤ)-Fintype.card (FacesAt T 1)-Fintype.card (FacesAt T 3) := by
  have h0 := finrank_cycles_zero_add_one T hT hconn
  have h1 := finrank_range_add_cycles T 1
  have h2 := finrank_range_add_cycles T 2
  have htop := topCycle_finrank T hT hpair hdual
  have hH := homology_rank_sum T hT 1
  rw [show (bdLinear T 1).range=boundaries T 0 from bdLinear_range T 0,
    boundaries_zero_eq_cycles T hT hconn] at h1
  rw [show (bdLinear T 2).range=boundaries T 1 from bdLinear_range T 1,htop] at h2
  norm_num at h0 h1 h2
  omega

end TopComb.DenseBipartite.EulerGenus

namespace TopComb.DenseBipartite.EulerGenus
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
variable {W : Type*} [LinearOrder W] [Fintype W]
variable (T : Set (Finset W))

/-- Triangles containing an edge correspond exactly to its link vertices.
The link-sphere theorem already proves that this link has two vertices. -/
theorem ridgeFacets_card_of_links (hL : LinkHomologySphere T 2)
    (s : FacesAt T 2) : (ridgeFacets T s).card=2 := by
  have hcard := ridge_card_two T 2 (by decide) hL s.val s.property.2 s.property.1
  rw [←hcard]
  let toTri (v : W) (hv : v∈ridgeExtensions T s.val) : FacesAt T 3 := by
    have h := Finset.mem_filter.mp hv
    exact ⟨insert v s.val,h.2,by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp
        h.1).2,s.property.2]⟩
  symm
  apply Finset.card_bij (s:=ridgeExtensions T s.val) (t:=ridgeFacets T s) toTri
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.subset_insert _ _⟩
  · intro v hv w hw hEq
    have hvn := (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hv).1)).2
    have he : insert v s.val=insert w s.val := congrArg Subtype.val hEq
    have hmem : v∈insert w s.val := he ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hmem).resolve_right hvn
  · intro t ht
    have hs := Finset.mem_filter.mp ht
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp
      (show (t.val\s.val).card=1 by
        rw [Finset.card_sdiff_of_subset hs.2,t.property.2,s.property.2])
    have ht' : insert v s.val=t.val := by
      rw [←Finset.singleton_union,←hv,Finset.sdiff_union_of_subset hs.2]
    have hv' : v∈t.val\s.val := hv.symm ▸ Finset.mem_singleton_self v
    have hExt : v∈ridgeExtensions T s.val := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hv').2⟩,?_⟩
      rw [ht']
      exact t.property.1
    exact ⟨v,hExt,Subtype.ext ht'⟩

theorem beta_one_euler_of_links (hT : ClosedFaces T) (hL : LinkHomologySphere T 2)
    (hconn : TargetConnected T) (hdual : DualConnected T) :
    (Module.finrank F (Homology T 1) : ℤ)=
      2+(Fintype.card (FacesAt T 2):ℤ)-Fintype.card (FacesAt T 1)-Fintype.card (FacesAt T 3) :=
  beta_one_euler T hT hconn (ridgeFacets_card_of_links T hL) hdual

end TopComb.DenseBipartite.EulerGenus

namespace TopComb.DenseBipartite.EulerGenus
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
variable {W : Type*} [DecidableEq W] [Fintype W]
variable (T : Set (Finset W))

/-- Reduced H_0 exactness forces the ordinary edge graph to be connected.
A component indicator vanishes on every edge boundary, but not on two
vertices in different components. -/
theorem targetConnected_of_H0_exact (w0 : W) (hw0 : ({w0}:Finset W)∈T)
    (hex : ∀ z, FaceSupported T 1 z→chainBd z=0→
      ∃ y,FaceSupported T 2 y ∧ chainBd y=z) : TargetConnected T := by
  refine ⟨w0,hw0,?_⟩
  intro w hw
  let step := fun x y : W=>x≠y ∧ ({x,y}:Finset W)∈T
  let R := fun x=>Relation.ReflTransGen step x w0
  have hR0 : R w0 := Relation.ReflTransGen.refl
  by_contra hn
  have hRw : ¬R w := hn
  let ψ : Finset W→F := fun s=>if ∃ v,s={v}∧R v then 1 else 0
  let φ : BorelDiagonal.Chains W→ₗ[F] F := Finsupp.linearCombination F ψ
  have hφ (s : Finset W) : φ (e s)=ψ s := by simp [φ,e]
  have hψ (v : W) : ψ {v}=if R v then 1 else 0 := by
    simp [ψ]
  have hEq (a b : W) (hab : a≠b) (he : ({a,b}:Finset W)∈T) : R a↔R b := by
    constructor
    · intro h
      exact Relation.ReflTransGen.head ⟨hab.symm,by rwa [Finset.pair_comm]⟩ h
    · intro h
      exact Relation.ReflTransGen.head ⟨hab,he⟩ h
  have hEdge (s : FacesAt T 2) : φ (chainBd (e s.val))=0 := by
    obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp s.property.2
    have he : ({a,b}:Finset W)∈T := hs ▸ s.property.1
    rw [hs,chainBd_e]
    simp [Finset.sum_insert,hab,Finset.erase_insert_of_ne,map_add,hφ,hψ,hEq a b hab he,
      BorelDiagonal.sum_self_zmod2]
  let z : BorelDiagonal.Chains W := e {w}+e {w0}
  have hz : FaceSupported T 1 z := by
    have hgrade := (chainGrade T 1).add_mem (chainGrade_e T 1 _ hw (by simp))
      (chainGrade_e T 1 _ hw0 (by simp))
    exact (chainGrade_iff T 1 z).mp hgrade
  have hbd : chainBd z=0 := by
    simp [z,map_add,chainBd_e,zmod_add_self]
  obtain ⟨y,hy,hbd'⟩ := hex z hz hbd
  have hygrade : y∈chainGrade T 2 := (chainGrade_iff T 2 y).mpr hy
  have hye := grade_expand T 2 ⟨y,hygrade⟩
  change y=∑ s : FacesAt T 2,y s.val • e s.val at hye
  have hzero : φ (chainBd y)=0 := by
    rw [hye]
    simp only [map_sum,map_smul]
    simp only [hEdge,smul_zero,Finset.sum_const_zero]
  rw [hbd',show z=e {w}+e {w0} from rfl,map_add,hφ,hφ,hψ,hψ] at hzero
  simp [hRw,hR0] at hzero

end TopComb.DenseBipartite.EulerGenus

namespace TopComb.DenseBipartite.EulerGenus
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
variable {W : Type*} [LinearOrder W] [Fintype W]
variable (T : Set (Finset W))

omit [Fintype W] in
lemma dual_of_ridge (hT : ClosedFaces T) (x y : FacesAt T 3)
    (a b : W) (hne : a≠b) (hx : ({a,b}:Finset W)⊆x.val)
    (hy : ({a,b}:Finset W)⊆y.val) :
    Relation.ReflTransGen (dualStep T) x y := by
  by_cases h : x=y
  · subst y; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      ⟨h,⟨⟨{a,b},hT _ x.property.1 _ hx,by simp [hne]⟩,hx,hy⟩⟩

omit [Fintype W] in
lemma link_vertex_of_triangle (hT : ClosedFaces T) (v : W) (x : FacesAt T 3)
    (hv : v∈x.val) :
    ∃ a, a≠v ∧ a∈x.val ∧ ({a}:Finset W)∈LinkFaces T {v} := by
  have hne : (x.val.erase v).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hv,x.property.2]
    decide
  obtain ⟨a,ha⟩ := hne
  obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
  refine ⟨a,hne,ha,?_⟩
  exact ⟨by simp [hne.symm],hT _ x.property.1 _ (Finset.insert_subset hv
      (Finset.singleton_subset_iff.mpr ha))⟩

lemma link_connected_of_links (hT : ClosedFaces T) (hB : FaceBound T 2)
    (hL : LinkHomologySphere T 2) (v : W) (hv : ({v}:Finset W)∈T) :
    TargetConnected (LinkFaces T {v}) := by
  obtain ⟨τ,hτ,hsub,hcard⟩ := pureFaces_of_homologySphere T 2 hB hL {v} (by simp) hv
  obtain ⟨a,_,_,ha⟩ := link_vertex_of_triangle T hT v ⟨τ,hτ,hcard⟩
    (hsub (Finset.mem_singleton_self v))
  apply targetConnected_of_H0_exact (LinkFaces T {v}) a ha
  exact (hL {v} (by simp) hv).1 1 (by simp)

/-- Adjacency in the edge graph of `T`. -/
def primalStep (x y : W) : Prop := x≠y ∧ ({x,y}:Finset W)∈T

omit [Fintype W] in
lemma primal_walk_between (hconn : TargetConnected T) {a b : W}
    (ha : ({a}:Finset W)∈T) (hb : ({b}:Finset W)∈T) :
    Relation.ReflTransGen (primalStep T) a b := by
  obtain ⟨w0,_,hwalk⟩ := hconn
  have h1 : Relation.ReflTransGen (primalStep T) a w0 := hwalk a ha
  have h2 : Relation.ReflTransGen (primalStep T) b w0 := hwalk b hb
  have h2' : Relation.ReflTransGen (Function.swap (primalStep T)) w0 b
      := Relation.ReflTransGen.swap w0 b h2
  have hs : Function.swap (primalStep T)≤primalStep T :=
    fun x y h=>⟨h.1.symm,by simpa only [Finset.pair_comm] using h.2⟩
  exact h1.trans (Relation.ReflTransGen.mono hs w0 b h2')

omit [Fintype W] in
lemma link_walk_dual (hT : ClosedFaces T) (v : W) {a b : W}
    (hwalk : Relation.ReflTransGen (primalStep (LinkFaces T {v})) a b)
    (ha : a≠v) :
    ∀ x y : FacesAt T 3, ({v,a}:Finset W)⊆x.val→({v,b}:Finset W)⊆y.val→
      Relation.ReflTransGen (dualStep T) x y := by
  induction hwalk with
  | refl =>
    intro x y hx hy
    exact dual_of_ridge T hT x y v a ha.symm hx hy
  | @tail b c hab hbc ih =>
    intro x y hx hy
    obtain ⟨hbcne,hface⟩ := hbc
    have hbv : b≠v := by
      intro he; subst b
      exact (Finset.disjoint_left.mp hface.1 (Finset.mem_singleton_self v)) (by simp)
    have hcv : c≠v := by
      intro he; subst c
      exact (Finset.disjoint_left.mp hface.1 (Finset.mem_singleton_self v)) (by simp)
    let z : FacesAt T 3 := ⟨{v,b,c},by convert hface.2 using 1; ext t; simp; tauto,
      by simp [hbv.symm,hcv.symm,hbcne]⟩
    have hz1 : ({v,b}:Finset W)⊆z.val :=
      Finset.insert_subset (by simp [z]) (Finset.singleton_subset_iff.mpr (by simp [z]))
    have hz2 : ({v,c}:Finset W)⊆z.val := by simp [z]
    exact (ih x z hx hz1).trans (dual_of_ridge T hT z y v c hcv.symm hz2 hy)

lemma dual_of_shared_vertex (hT : ClosedFaces T) (hB : FaceBound T 2)
    (hL : LinkHomologySphere T 2) (v : W) (x y : FacesAt T 3)
    (hx : v∈x.val) (hy : v∈y.val) :
    Relation.ReflTransGen (dualStep T) x y := by
  have hv : ({v}:Finset W)∈T := hT _ x.property.1 _ (Finset.singleton_subset_iff.mpr hx)
  obtain ⟨a,han,ha,hla⟩ := link_vertex_of_triangle T hT v x hx
  obtain ⟨b,_,hb,hlb⟩ := link_vertex_of_triangle T hT v y hy
  have hconn := link_connected_of_links T hT hB hL v hv
  exact link_walk_dual T hT v (primal_walk_between (LinkFaces T {v}) hconn hla hlb) han x y
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr ha))
    (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hb))

lemma primal_walk_dual (hT : ClosedFaces T) (hB : FaceBound T 2)
    (hL : LinkHomologySphere T 2) {a b : W}
    (hwalk : Relation.ReflTransGen (primalStep T) a b) :
    ∀ x y : FacesAt T 3,a∈x.val→b∈y.val→Relation.ReflTransGen (dualStep T) x y := by
  induction hwalk with
  | refl =>
    intro x y hx hy
    exact dual_of_shared_vertex T hT hB hL a x y hx hy
  | @tail b c hab hbc ih =>
    intro x y hx hy
    obtain ⟨τ,hτ,hsub,hcard⟩ := pureFaces_of_homologySphere T 2 hB hL {b,c} (by simp) hbc.2
    let z : FacesAt T 3 := ⟨τ,hτ,hcard⟩
    exact (ih x z hx (hsub (by simp))).trans
      (dual_of_shared_vertex T hT hB hL c z y (hsub (by simp)) hy)

/-- The ordinary closed surface axioms already imply connectivity of
the dual triangle graph; no extra dual connectivity assumption. -/
theorem dualConnected_of_links (hT : ClosedFaces T) (hB : FaceBound T 2)
    (hL : LinkHomologySphere T 2) (hconn : TargetConnected T) :
    DualConnected T := by
  obtain ⟨w0,hw0,hwalk⟩ := hconn
  obtain ⟨τ,hτ,hsub,hcard⟩ := pureFaces_of_homologySphere T 2 hB hL {w0} (by simp) hw0
  refine ⟨⟨τ,hτ,hcard⟩,?_⟩
  intro t
  have hne : t.val.Nonempty := Finset.card_pos.mp (by rw [t.property.2]; decide)
  obtain ⟨v,hv⟩ := hne
  have hvT : ({v}:Finset W)∈T := hT _ t.property.1 _ (Finset.singleton_subset_iff.mpr hv)
  exact primal_walk_dual T hT hB hL (hwalk _ hvT) t _ hv (hsub (by simp))

theorem beta_one_euler_closed_link_manifold (hT : ClosedFaces T) (hB : FaceBound T 2)
    (hL : LinkHomologySphere T 2) (hconn : TargetConnected T) :
    (Module.finrank F (Homology T 1) : ℤ)=
      2+(Fintype.card (FacesAt T 2):ℤ)-Fintype.card (FacesAt T 1)-Fintype.card (FacesAt T 3) :=
  beta_one_euler_of_links T hT hL hconn (dualConnected_of_links T hT hB hL hconn)

end TopComb.DenseBipartite.EulerGenus

namespace TopComb.DenseBipartite.EulerGenus
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
open TopComb.DenseBipartite.FineCover AbstractSimplicialComplex
variable {W X : Type*} [LinearOrder W] [Fintype W] [MetricSpace X]

omit [Fintype W] in
lemma augmentedFaces_closed (K : AbstractSimplicialComplex W) :
    ClosedFaces (augmentedFaces K) := by
  intro s hs t ht
  rcases hs with he|hs
  · exact Or.inl (Finset.subset_empty.mp (he ▸ ht))
  · by_cases h0 : t=∅
    · exact Or.inl h0
    · exact Or.inr (K.isRelLowerSet_faces.mem_of_le hs ht (Finset.nonempty_iff_ne_empty.mpr h0))

omit [LinearOrder W] [Fintype W] in
lemma augmentedFaces_bound (K : AbstractSimplicialComplex W)
    (hD : ∀ s∈K,s.card≤3) : FaceBound (augmentedFaces K) 2 := by
  intro s hs
  rcases hs with rfl|h
  · simp
  · exact hD s h

omit [Fintype W] in
/-- Connectedness of the realized space gives connectedness of the actual
edge graph via its open stars, even without any separate combinatorial
connectedness hypothesis. -/
theorem targetConnected_of_connectedRealization [ConnectedSpace X]
    (K : AbstractSimplicialComplex W) (h : K.Realization ≃ₜ X) :
    TargetConnected (augmentedFaces K) := by
  let U := openStar K h
  have hU : ∀ i,IsOpen (U i) := by
    intro i
    exact isOpen_lt continuous_const ((continuous_apply i).comp
      (K.continuous_realization_coe.comp h.symm.continuous))
  have hcover : ∀ x : X,∃ i,x∈U i := by
    intro x
    obtain ⟨v,hv⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem (h.symm x))
    exact ⟨v,Realization.pos_of_mem_support K (h.symm x) hv⟩
  have hnerve : ∀ i j, i≠j→(∃ x : X,x∈U i∧x∈U j)→({i,j}:Finset W)∈augmentedFaces K := by
    intro i j _ ⟨x,hi,hj⟩
    refine Or.inr (K.isRelLowerSet_faces.mem_of_le (K.support_mem (h.symm x)) ?_ (by simp))
    exact Finset.insert_subset (Finsupp.mem_support_iff.mpr (ne_of_gt hi))
      (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr (ne_of_gt hj)))
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  obtain ⟨w0,hw0⟩ := hcover x0
  refine ⟨w0,Or.inr (K.singleton_mem w0),?_⟩
  intro v _
  have hv : h (K.vertex v)∈U v := by
    change 0<(h.symm (h (K.vertex v))).1 v
    rw [h.symm_apply_apply,K.vertex_val]
    simp
  have hp := carrierWalk U Set.univ hU (fun x _=>hcover x) isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ _) hv hw0
  apply Relation.ReflTransGen.mono (r:=carrierStep U Set.univ) _ _ _ hp
  intro i j hij
  obtain ⟨hne,x,_,hi,hj⟩ := hij
  exact ⟨hne,hnerve i j hne ⟨x,hi,hj⟩⟩

/-- A closed connected surface may be specified by arbitrarily fine
homeomorphic finite triangulations with conventional homology-sphere links
and an Euler-genus bound. The first Betti number is calculated, not assumed.
The fine-mesh property and the link conditions concern only the ambient
space, never a particular graph or closure operator. -/
def HasFineEulerTriangulations (X : Type*) [MetricSpace X] (g : ℕ) : Prop :=
  ∀ ε : ℝ,0<ε→∃ n : ℕ,∃ K : AbstractSimplicialComplex (Fin n),
    ∃ h : K.Realization ≃ₜ X,
      (∀ s∈K,s.card≤3) ∧ LinkHomologySphere (augmentedFaces K) 2 ∧
      (2+(Fintype.card (FacesAt (augmentedFaces K) 2):ℤ)-
        Fintype.card (FacesAt (augmentedFaces K) 1)-
        Fintype.card (FacesAt (augmentedFaces K) 3) ≤ g) ∧
      ∀ s∈K,∀ x y : K.Realization,
        x.1.support⊆s→y.1.support⊆s→dist (h x) (h y)<ε

theorem hasFineTriangulations_of_euler {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    (g : ℕ) (h : HasFineEulerTriangulations Y g) : HasFineTriangulations Y g := by
  intro ε hε
  obtain ⟨n,K,φ,hD,hL,hχ,hmesh⟩ := h ε hε
  have hT := augmentedFaces_closed K
  have hB := augmentedFaces_bound K hD
  have hconn := targetConnected_of_connectedRealization K φ
  have hβ := beta_one_euler_closed_link_manifold _ hT hB hL hconn
  refine ⟨n,K,φ,hT,hB,hL,hconn,?_,hmesh⟩
  omega

/-- The square-root Radon bound with Euler genus in place of homological
rank, for connected metric spaces with fine closed homology-surface
triangulations. -/
theorem radonFree_sqrt_bound_eulerGenus {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    (cl : ClosureOperator (Set Y)) (g B : ℕ) (P : Finset Y) (hB : 1≤B)
    (hRadon : TopComb.SurfaceRadon.RadonFreeOn cl (P : Set Y))
    (hpair : TopComb.SurfaceRadon.ConnectedPairProperty cl (P : Set Y) (B+1))
    (htri : HasFineEulerTriangulations Y g) :
    P.card < (B+1)*radonThreshold B g :=
  radonFree_sqrt_bound_of_fineTriangulations cl g B P hB hRadon hpair
    (hasFineTriangulations_of_euler g htri)

end TopComb.DenseBipartite.EulerGenus
