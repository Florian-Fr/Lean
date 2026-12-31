import RandomThresholds.PlanarEnumerationPrivateEdge
import RandomThresholds.PlanarEnumerationLaminar
import RandomThresholds.PruningCleanFamily

/-! Actual clean leaf disks: recover old face and edge incidence,
private internal edges and exclusive dual connectivity, directly
from the genuine marked planar sheet. -/
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning TriComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ} {G : SimpleGraph (Fin n)}
variable (S : I→PC V) (i : I) (hS : (S i).IsCombinatorialSphere 2)
variable (lab : I×V→Fin n) (M : Finset (I×Finset V))
variable (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
variable {r : Finset V} {T : BlockTree V} (h : Represents (S i) r T)
variable {b : IrredBlock V} (hb : LeafIn b T)
variable (hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i)
variable (P : CleanLabelledPatch G b.sphere (fun v => lab (i,v)))
variable (A : FaceState (actualFlagTriComplex G).incident)
variable (hcover : ∀ f∈A.faces, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest G.cliqueComplex f)
variable (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉M →
      ∃ F∈A.faces, originalTriangleTest G.cliqueComplex F=f.image (fun v => lab (j,v)))

def leafletCap (b : IrredBlock V) : PatchF b.sphere := ⟨b.root,b.root_mem,b.root_card⟩

include h hb hclean haux in
theorem leaflet_old_faces : ∀ f : PatchF b.sphere, f≠leafletCap b → P.labels.face f∈A.faces := by
  intro f hfc
  have hfn : f.val≠b.root := fun he => hfc (Subtype.ext he)
  obtain ⟨F,hF,he⟩ := haux i f.val (represented_leaf_facet h hb f.property.1 f.property.2 hfn)
    f.property.2 (fun hm => hclean f.val f.property.1 f.property.2 ((mem_sheetMarks M i f.val).mpr hm))
  have hEq := originalTriangleTest_injective G.cliqueComplex ((P.face_exact f).trans he.symm)
  exact hEq.symm ▸ hF

include h hb hclean haux in
theorem leaflet_old_edges : ∀ e : PatchE b.sphere, P.labels.edge e∈A.edges := by
  intro e
  obtain ⟨f,hf,hfc,hfn,hsub⟩ := noncap_triangle_over_edge b e.property.1 e.property.2
  let F : PatchF b.sphere := ⟨f,hf,hfc⟩
  have hinc : (actualFlagTriComplex G).incident (P.labels.edge e) (P.labels.face F) :=
    (original_incident_subset G.cliqueComplex _ _).mpr (by rw [P.edge_exact,P.face_exact]; exact image_subset_image hsub)
  exact A.closed _ (leaflet_old_faces S i lab M h hb hclean P A haux F
    (fun h => hfn (congrArg Subtype.val h))) _ hinc

include hS hdup h hb hclean hcover in
/-- Any original shared edge of two distinct noncap faces is actually
an internal edge of the clean leaf, and has at most two ambient old
cofaces. -/
theorem leaflet_internal_degree
    (u v : PatchF b.sphere) (hu : u≠leafletCap b) (hv : v≠leafletCap b)
    (hne : u≠v) (e : OriginalEdge G.cliqueComplex)
    (heu : (actualFlagTriComplex G).incident e (P.labels.face u))
    (hev : (actualFlagTriComplex G).incident e (P.labels.face v)) :
    (actualFlagTriComplex G).degreeIn A.faces e ≤ 2 := by
  classical
  let X := actualFlagTriComplex G
  let Z := P.labels.complex X b.sphere
  let g := P.labels.cellMap X b.sphere
  obtain ⟨j,hj⟩ := heu
  let a := (Z.boundary u j).1
  have ha : g.edge a=e := (congrArg Prod.fst (g.boundary_comm u j)).symm.trans hj
  have ia : Z.incident a u := ⟨j,rfl⟩
  have ib : Z.incident a v := (g.incident_map_iff P.edge_inj a v).mp (ha.symm ▸ hev)
  have hac : ¬ Z.incident a (leafletCap b) := by
    intro hc
    have hdeg := P.labels.sphere_degree X b.sphere b.sphere_isSphere a
    have hh := mem_pair_of_card_le_two (univ.filter fun f : PatchF b.sphere => Z.incident a f)
      (by simpa only [TriComplex.degree] using hdeg)
      (mem_filter.mpr ⟨mem_univ _,ia⟩) (mem_filter.mpr ⟨mem_univ _,ib⟩) hne
      (mem_filter.mpr ⟨mem_univ _,hc⟩)
    exact hh.elim (fun hh=>hu hh.symm) (fun hh=>hv hh.symm)
  have hnot : ¬a.val⊆b.root := fun he => hac ((P.labels.incident_iff X b.sphere a (leafletCap b)).mpr he)
  have hsub : A.faces.filter (X.incident e) ⊆ ({P.labels.face u,P.labels.face v} : Finset _) := by
    intro f hf
    obtain ⟨hf,hinc⟩ := mem_filter.mp hf
    obtain ⟨w,hw,hlabel⟩ := clean_leaf_private_edge S i hS lab M hdup h hb hclean P A.faces hcover a hnot f hf (by change X.incident (g.edge a) f; rw [ha]; exact hinc)
    have iw : Z.incident a w := (g.incident_map_iff P.edge_inj a w).mp (by
      change X.incident (g.edge a) (P.labels.face w)
      rw [ha,hlabel]
      exact hinc)
    have hdeg := P.labels.sphere_degree X b.sphere b.sphere_isSphere a
    rcases mem_pair_of_card_le_two (univ.filter fun f : PatchF b.sphere => Z.incident a f)
      (by simpa only [TriComplex.degree] using hdeg)
      (mem_filter.mpr ⟨mem_univ _,ia⟩) (mem_filter.mpr ⟨mem_univ _,ib⟩) hne
      (mem_filter.mpr ⟨mem_univ _,iw⟩) with hq|hq
    · rw [hq] at hlabel
      exact hlabel ▸ mem_insert_self _ _
    · rw [hq] at hlabel
      exact hlabel ▸ mem_insert_of_mem (mem_singleton_self _)
  exact (card_le_card hsub).trans (by simp [card_pair (fun hh=>hne (P.face_inj hh))])

def leafletDiskFaces : Finset (OriginalTriangle G.cliqueComplex) :=
  (univ.erase (leafletCap b)).image P.labels.face

theorem leafletDiskFaces_mem (f : OriginalTriangle G.cliqueComplex) :
    f∈leafletDiskFaces i lab P ↔ ∃ u : PatchF b.sphere, u≠leafletCap b ∧ P.labels.face u=f := by
  classical
  simp [leafletDiskFaces]

include h hb hclean haux in
theorem leafletDiskFaces_old : leafletDiskFaces i lab P⊆A.faces := by
  intro f hf
  obtain ⟨u,hu,rfl⟩ := (leafletDiskFaces_mem i lab P f).mp hf
  exact leaflet_old_faces S i lab M h hb hclean P A haux u hu

include h hb in
theorem leafletDiskFaces_connected :
    (exclusiveDual (fun e (f : {f : OriginalTriangle G.cliqueComplex // f∈leafletDiskFaces i lab P}) =>
      (actualFlagTriComplex G).incident e f.1)).Connected := by
  classical
  let B := sdiffFacets b.sphere (simplex b.root) 2
  have hB := (represented_leaf_disk h hb).1
  change B.IsCombinatorialBall 2 at hB
  have hface {f : Finset V} (hf : f∈B) (hc : f.card=3) : f∈b.sphere ∧ f≠b.root := by
    obtain ⟨hne,F,hF,hFc,hn,hsub⟩ := mem_sdiffFacets_iff.mp hf
    have he := eq_of_subset_of_card_le hsub (by omega)
    subst F
    exact ⟨hF,fun h => hn (mem_simplex.mpr ⟨hne,h.le⟩)⟩
  have hrev (f : PatchF b.sphere) (hf : f≠leafletCap b) : f.val∈B := by
    have hn : f.val≠b.root := fun he => hf (Subtype.ext he)
    exact mem_sdiffFacets_iff.mpr ⟨card_pos.mp (by have := f.property.2; omega),f.val,
      f.property.1,f.property.2,fun he => hn (eq_of_subset_of_card_le (mem_simplex.mp he).2 (by rw [b.root_card,f.property.2])),Subset.rfl⟩
  let U := {f : Finset V // f∈B ∧ f.card=3}
  let D := {f : OriginalTriangle G.cliqueComplex // f∈leafletDiskFaces i lab P}
  let X := actualFlagTriComplex G
  let map : U→D := fun f =>
    let u : PatchF b.sphere := ⟨f.1,(hface f.2.1 f.2.2).1,f.2.2⟩
    ⟨P.labels.face u,(leafletDiskFaces_mem i lab P _).mpr
      ⟨u,fun he => (hface f.2.1 f.2.2).2 (congrArg Subtype.val he),rfl⟩⟩
  have hsurj : Function.Surjective map := by
    intro f
    obtain ⟨u,hu,he⟩ := (leafletDiskFaces_mem i lab P _).mp f.2
    exact ⟨⟨u.1,hrev u hu,u.2.2⟩,Subtype.ext he⟩
  have hmap (f g : U) (ha : RidgeAdjacent 2 f.1 g.1) :
      (exclusiveDual (fun e (t : D) => X.incident e t.1)).Adj (map f) (map g) := by
    have hfg : f.val≠g.val := (ridgeAdjacent_def 2 _ _).mp ha |>.1
    have hc : (f.val∩g.val).card=2 := by
      simpa only [← coe_inter,Set.ncard_coe_finset] using (ridgeAdjacent_def 2 _ _).mp ha |>.2
    let u : PatchF b.sphere := ⟨f.1,(hface f.2.1 f.2.2).1,f.2.2⟩
    let v : PatchF b.sphere := ⟨g.1,(hface g.2.1 g.2.2).1,g.2.2⟩
    let e : PatchE b.sphere := ⟨f.val∩g.val,(b.sphere.isRelLowerSet_faces u.2.1).2 inter_subset_left
      (card_pos.mp (by omega)),hc⟩
    let Z := P.labels.complex X b.sphere
    let Gmap := P.labels.cellMap X b.sphere
    have hI : Z.incident e u := (P.labels.incident_iff X b.sphere e u).mpr inter_subset_left
    have hJ : Z.incident e v := (P.labels.incident_iff X b.sphere e v).mpr inter_subset_right
    have huv : u≠v := fun he => hfg (congrArg (fun t : PatchF b.sphere => t.val) he)
    have hne : map f≠map g := fun he => huv (P.face_inj (congrArg Subtype.val he))
    refine ⟨hne,P.labels.edge e,?_⟩
    intro t
    constructor
    · intro ht
      obtain ⟨w,hw,he⟩ := (leafletDiskFaces_mem i lab P _).mp t.2
      have hW : Z.incident e w := (Gmap.incident_map_iff P.edge_inj e w).mp (by
        change X.incident (P.labels.edge e) (P.labels.face w)
        rw [he]; exact ht)
      have hdeg := P.labels.sphere_degree X b.sphere b.sphere_isSphere e
      rcases mem_pair_of_card_le_two (univ.filter fun a : PatchF b.sphere => Z.incident e a)
        (by simpa only [TriComplex.degree] using hdeg)
        (mem_filter.mpr ⟨mem_univ _,hI⟩) (mem_filter.mpr ⟨mem_univ _,hJ⟩) huv
        (mem_filter.mpr ⟨mem_univ _,hW⟩) with hh|hh
      · exact Or.inl (Subtype.ext (he.symm.trans (congrArg P.labels.face hh)))
      · exact Or.inr (Subtype.ext (he.symm.trans (congrArg P.labels.face hh)))
    · rintro (rfl|rfl)
      · exact (Gmap.incident_map_iff P.edge_inj e u).mpr hI
      · exact (Gmap.incident_map_iff P.edge_inj e v).mpr hJ
  have hnonempty : Nonempty D := by
    obtain ⟨e,p,q,hei,hpq,hp,hq,hadj⟩ := internal_adjacent_pair_exists b
    exact ⟨⟨P.labels.face p,(leafletDiskFaces_mem i lab P _).mpr ⟨p,fun h=>hp (congrArg Subtype.val h),rfl⟩⟩⟩
  refine ⟨?_⟩
  intro f g
  obtain ⟨a,rfl⟩ := hsurj f
  obtain ⟨c,rfl⟩ := hsurj g
  rw [SimpleGraph.reachable_iff_reflTransGen]
  exact (ball_dual_path hB a c).lift map (fun _ _ he => hmap _ _ he)

#print axioms leafletDiskFaces_connected
#print axioms leaflet_old_faces
#print axioms leaflet_internal_degree
end
end RandomThresholds.PlanarEnumeration
