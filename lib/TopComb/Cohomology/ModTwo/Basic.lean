module

public import TopComb.Index.DoubleCover
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

@[expose] public section

/-!
# Mod-2 singular cochains and classes

`Height.F = ZMod 2`, the mod-2 singular cochain complex `Height.Cx` of a simplicial set, its
1-cycles, edge values, and the degree-one classes `Height.H X 1` with restriction to subspaces;
signs and adjustments of mod-2 labels.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Compress.lean`
(general part), `TopologicalFLM/Primitives.lean`.
-/

noncomputable section
open Set Topology
namespace TopComb

namespace Height
open TopologicalSpace
abbrev F := ZMod 2
theorem bit (x : F) : x = 0 ∨ x = 1 := (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x
def sign (x : F) : ℝ := if x = 0 then 1 else -1
@[simp] theorem abs_sign (x : F) : |sign x| = 1 := by unfold sign; split_ifs <;> norm_num
@[simp] theorem square (x : F) : sign x * sign x = 1 := by unfold sign; split_ifs <;> norm_num
theorem negate {x y : F} (h : x ≠ y) : sign x = -sign y := by
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> simp_all [sign]
def adjust (x : F) (t : ℝ) := if 0 < t then x else x+1
theorem adjust_flip (x y : F) (h : x ≠ y) {t : ℝ} (ht : t ≠ 0) : adjust x t = adjust y (-t) := by
  have eq : ∀ a b : F, a ≠ b → a = b+1 := by decide
  rcases lt_or_gt_of_ne ht with ht|ht
  · simpa [adjust,ht,ht.not_gt] using (eq _ _ h.symm).symm
  simpa [adjust,ht,ht.not_gt] using eq _ _ h

variable {V : Type*} [Fintype V] [Nonempty V] (K : AbstractSimplicialComplex V)

end Height

end TopComb

end

@[expose] public section

noncomputable section
open Set Topology
namespace TopComb

namespace Height
open CategoryTheory Limits MonoidalCategory TauCeti
open scoped Simplicial

abbrev R := ModuleCat.of F F
abbrev Cx (S : SSet.{0}) := (S.chainComplex R).linearYonedaObj F R
abbrev Z (S : SSet.{0}) := (Cx S).cycles 1
abbrev valC (S : SSet.{0}) (n : ℕ) := cochainValuesEquiv F R S n
def edge {S : SSet.{0}} (z : Z S) : S _⦋1⦌ → F := valC S 1 ((Cx S).iCycles 1 z)
abbrev mapC {S T : SSet.{0}} (f : S ⟶ T) := SSet.cochainComplexMap (R := R) (k := F) (M := R) f
abbrev mapZ {S T : SSet.{0}} (f : S ⟶ T) := HomologicalComplex.cyclesMap (mapC f) 1
abbrev cl (S : SSet.{0}) := (Cx S).homologyπ 1

theorem edge_map {S T : SSet.{0}} (f : S ⟶ T) (z : Z T) (σ : S _⦋1⦌) :
    edge (mapZ f z) σ = edge z (f.app _ σ) := by
  unfold edge
  rw [← ModuleCat.comp_apply,HomologicalComplex.cyclesMap_i,ModuleCat.comp_apply,SSet.cochainComplexMap_f_apply]
  exact cochainValuesEquiv_chainComplexMap F R S f 1 _ σ

theorem cob (S : SSet.{0}) (z : Z S) : cl S z = 0 ↔
    ∃ b : S _⦋0⦌ → F, ∀ σ : S _⦋1⦌, edge z σ = b (S.δ 0 σ) - b (S.δ 1 σ) := by
  have form (p : (Cx S).X 0) (σ : S _⦋1⦌) :
      edge ((Cx S).toCycles 0 1 p) σ = valC S 0 p (S.δ 0 σ) - valC S 0 p (S.δ 1 σ) := by
    unfold edge
    rw [← ModuleCat.comp_apply,HomologicalComplex.toCycles_i,TauCeti.ChainComplex.linearYonedaObj_d_apply]
    exact cochainValuesEquiv_d_one_zero F R S p σ
  rw [HomologicalComplex.moduleCat_homologyπ_eq_zero_iff (m := 0) _ (by simp)]
  constructor
  · rintro ⟨p,rfl⟩; exact ⟨valC S 0 p,form p⟩
  rintro ⟨b,hb⟩
  let p : (Cx S).X 0 := (valC S 0).symm b
  have eq : valC S 0 p = b := (valC S 0).apply_symm_apply b
  refine ⟨p,(ModuleCat.mono_iff_injective ((Cx S).iCycles 1)).mp inferInstance ((valC S 1).injective ?_)⟩
  exact funext fun σ => (form p σ).trans (by rw [eq]; exact (hb σ).symm)

theorem map_cl {S T : SSet.{0}} (f : S ⟶ T) (z : Z T) :
    HomologicalComplex.homologyMap (mapC f) 1 (cl T z) = cl S (mapZ f z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (mapC f) 1) z

abbrev Sing (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev H (X : Type) [TopologicalSpace X] (d : ℕ) := (TopCat.of X).singularCohomology R F R d
abbrev E₁ (X : Type) [TopologicalSpace X] := (Sing X) _⦋1⦌
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev inc (U : Set X) := TopCat.ofHom (ContinuousMap.subtypeVal U)
abbrev incl (U : Set X) := TopCat.toSSet.map (inc U)
abbrev res (U : Set X) := TopCat.singularCohomologyMap (R := R) (k := F) (M := R) (inc U) 1
abbrev path (s : E₁ X) := (TopCat.of X).toSSetObjEquiv _ s
abbrev push (U : Set X) (s : E₁ U) : E₁ X := (incl U).app _ s
abbrev fst (s : E₁ X) : X := TauCeti.TopCat.source₁ s
abbrev lst (s : E₁ X) : X := TauCeti.TopCat.target₁ s

theorem path_push (U : Set X) (s : E₁ U) (i) : path (push U s) i = (path s i).val :=
  DFunLike.congr_fun (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app (inc U) s) i
theorem fst_push (U : Set X) (s : E₁ U) : fst (push U s) = (fst s).val := path_push _ _ _
theorem lst_push (U : Set X) (s : E₁ U) : lst (push U s) = (lst s).val := path_push _ _ _
theorem factor (U : Set X) (s : E₁ X) (hs : range (path s) ⊆ U) : ∃ a, push U a = s := by
  let f : C(Convexity.StdSimplex ℝ (Fin 2),↥U) := ⟨fun i => ⟨path s i,hs (mem_range_self i)⟩,(path s).continuous.subtype_mk _⟩
  let a := ((TopCat.of ↥U).toSSetObjEquiv (Opposite.op ⦋1⦌)).symm f
  refine ⟨a,((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun i => ?_)⟩
  change path (push U a) i = path s i
  rw [path_push,show path a = f from Equiv.apply_symm_apply _ _]; rfl

def Primitive (z : Z (Sing X)) (U : Set X) (b : X → F) :=
  ∀ s : E₁ X, range (path s) ⊆ U → edge z s = b (lst s) - b (fst s)

theorem exists_primitive (z : Z (Sing X)) (U : Set X) (h : res U (cl _ z) = 0) :
    ∃ b, Primitive z U b := by
  classical
  have hh := (map_cl (incl U) z).symm.trans h
  obtain ⟨b,hb⟩ := (cob _ _).mp hh
  let f (x : U) := b (TopCat.toSSetObj₀Equiv.symm x)
  refine ⟨fun x => if hx : x ∈ U then f ⟨x,hx⟩ else 0,?_⟩
  intro s hs
  obtain ⟨a,rfl⟩ := factor U s hs
  have eq : edge z (push U a) = f (lst a) - f (fst a) := by
    rw [← edge_map, hb]
    unfold f lst fst
    rw [← TauCeti.TopCat.toSSetObj₀Equiv_δ_zero,← TauCeti.TopCat.toSSetObj₀Equiv_δ_one]
    simp
  simpa [fst_push,lst_push] using eq

theorem constant_difference {U V : Set X} (hconn : (U ∩ V).Nonempty → ContractibleSpace ↥(U ∩ V))
    {a b : X → F} {z : Z (Sing X)} (ha : Primitive z U a) (hb : Primitive z V b) :
    ∃ t, ∀ x ∈ U, x ∈ V → t = a x - b x := by
  by_cases h : (U ∩ V).Nonempty
  · have := hconn h
    obtain ⟨x,hx⟩ := h
    refine ⟨a x - b x,fun y hy hz => ?_⟩
    let p := PathConnectedSpace.somePath (⟨x,hx⟩ : ↥(U ∩ V)) ⟨y,hy,hz⟩
    let e : E₁ ↥(U ∩ V) := TauCeti.TopCat.simplex₁ p.toContinuousMap
    let s := push (U ∩ V) e
    have h₁ : fst s = x := by rw [fst_push]; simp [fst,e,p]
    have h₂ : lst s = y := by rw [lst_push]; simp [lst,e,p]
    have hs : range (path s) ⊆ U ∩ V := by rintro _ ⟨i,rfl⟩; rw [path_push]; exact (path e i).property
    have he := (ha s (hs.trans inter_subset_left)).symm.trans (hb s (hs.trans inter_subset_right))
    rw [h₁,h₂] at he
    linear_combination -he
  exact ⟨0,fun x hx hy => (h ⟨x,hx,hy⟩).elim⟩

end Height

end TopComb

end

end
