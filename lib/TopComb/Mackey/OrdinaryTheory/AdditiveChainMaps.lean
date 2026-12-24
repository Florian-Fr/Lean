module

public import TopComb.Mackey.OrdinaryTheory.ChainTheories
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Additive chain maps between complexes over different rings

A family of additive maps between the terms of two complexes of modules, commuting with the
differentials, induces homomorphisms on homology. In contrast to morphisms of complexes the two
complexes may consist of modules over different rings and in different universes.

* `AdditiveChainMap K L`, `AdditiveChainMap.homologyHom`: the induced homomorphisms, with their
  values on classes of cycles (`homologyHom_π`) and functoriality;
* `AdditiveChainMap.bijective_homologyHom`: bijective chain maps;
* `AdditiveChainMap.homologyHom_δ`: compatibility with connecting homomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace TopComb

universe w w' w''

variable {ι : Type*} {c : ComplexShape ι} {k k' k'' : Type*} [Ring k] [Ring k'] [Ring k'']

/-- A family of additive maps between the terms of two complexes of modules, possibly over different
rings, commuting with the differentials. -/
structure AdditiveChainMap (K : HomologicalComplex (ModuleCat.{w} k) c)
    (L : HomologicalComplex (ModuleCat.{w'} k') c) where
  /-- The maps in the single degrees. -/
  f : ∀ i, K.X i →+ L.X i
  comm : ∀ i j x, f j (K.d i j x) = L.d i j (f i x)

namespace AdditiveChainMap

variable {K : HomologicalComplex (ModuleCat.{w} k) c} {L : HomologicalComplex (ModuleCat.{w'} k') c}

/-- A morphism of complexes as an additive chain map. -/
def ofHom {L : HomologicalComplex (ModuleCat.{w} k) c} (φ : K ⟶ L) : AdditiveChainMap K L where
  f i := (φ.f i).hom.toAddMonoidHom
  comm i j x := (Hom.comm_apply φ i j x).symm

variable (φ : AdditiveChainMap K L)

/-- The induced map on cycles. -/
def cyclesHom (n : ι) : K.cycles n →+ L.cycles n where
  toFun z := L.moduleCatCyclesMk (φ.f n (K.iCycles n z)) _ rfl (by
    rw [← φ.comm]
    exact (congrArg _ (K.moduleCat_d_iCycles_apply n _ z)).trans (map_zero _))
  map_zero' := L.moduleCat_iCycles_injective n (by
    rw [iCycles_moduleCatCyclesMk, map_zero, map_zero, map_zero])
  map_add' x y := L.moduleCat_iCycles_injective n (by
    rw [iCycles_moduleCatCyclesMk, map_add, map_add, map_add, iCycles_moduleCatCyclesMk,
      iCycles_moduleCatCyclesMk])

@[simp]
theorem iCycles_cyclesHom (n : ι) (z : K.cycles n) :
    L.iCycles n (φ.cyclesHom n z) = φ.f n (K.iCycles n z) :=
  iCycles_moduleCatCyclesMk _ _ _ _ _ _

/-- **The homomorphism on homology** induced by an additive chain map. -/
def homologyHom (n : ι) : K.homology n →+ L.homology n :=
  (K.homologyπ n).hom.toAddMonoidHom.liftOfSurjective (K.moduleCat_homologyπ_surjective n)
    ⟨(L.homologyπ n).hom.toAddMonoidHom.comp (φ.cyclesHom n), fun z hz => by
      obtain ⟨y, hy⟩ := (K.moduleCat_homologyπ_eq_zero_iff rfl z).1 hz
      refine (L.moduleCat_homologyπ_eq_zero_iff rfl _).2 ⟨φ.f _ y, ?_⟩
      refine L.moduleCat_iCycles_injective n ?_
      rw [moduleCat_iCycles_toCycles_apply, iCycles_cyclesHom, ← hy,
        moduleCat_iCycles_toCycles_apply, φ.comm]⟩

@[simp]
theorem homologyHom_π (n : ι) (z : K.cycles n) :
    φ.homologyHom n (K.homologyπ n z) = L.homologyπ n (φ.cyclesHom n z) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem homologyHom_ofHom {L : HomologicalComplex (ModuleCat.{w} k) c} (ψ : K ⟶ L) (n : ι)
    (x : K.homology n) : (ofHom ψ).homologyHom n x = homologyMap ψ n x := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n x
  rw [homologyHom_π, moduleCat_homologyMap_homologyπ]
  refine congrArg _ (L.moduleCat_iCycles_injective n ?_)
  rw [iCycles_cyclesHom, moduleCat_iCycles_cyclesMap_apply]
  rfl

/-- Equal maps in the single degrees induce equal homomorphisms on homology. -/
theorem homologyHom_congr (φ ψ : AdditiveChainMap K L) (h : ∀ i x, φ.f i x = ψ.f i x) (n : ι)
    (x : K.homology n) : φ.homologyHom n x = ψ.homologyHom n x := by
  have : φ = ψ := by
    cases φ
    cases ψ
    congr
    exact funext fun i => AddMonoidHom.ext (h i)
  rw [this]

/-- A chain map which is a sum of morphisms of complexes in every degree induces the sum of the
homomorphisms. -/
theorem homologyHom_eq_sum {L : HomologicalComplex (ModuleCat.{w} k) c} {I : Type*} [Fintype I]
    (φ : AdditiveChainMap K L) (ψ : I → (K ⟶ L)) (h : ∀ i x, φ.f i x = ∑ j, (ψ j).f i x) (n : ι)
    (x : K.homology n) : φ.homologyHom n x = ∑ j, homologyMap (ψ j) n x := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n x
  rw [homologyHom_π, Finset.sum_congr rfl fun j _ => moduleCat_homologyMap_homologyπ (ψ j) n z,
    ← map_sum]
  refine congrArg _ (L.moduleCat_iCycles_injective n ?_)
  rw [iCycles_cyclesHom, h, map_sum]
  exact Finset.sum_congr rfl fun j _ => (moduleCat_iCycles_cyclesMap_apply _ _ (ψ j) z).symm

/-- A chain map which is the multiplication by a natural number in every degree. -/
theorem homologyHom_eq_nsmul (φ : AdditiveChainMap K K) (m : ℕ) (h : ∀ i x, φ.f i x = m • x)
    (n : ι) (x : K.homology n) : φ.homologyHom n x = m • x := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n x
  rw [homologyHom_π, ← map_nsmul]
  refine congrArg _ (K.moduleCat_iCycles_injective n ?_)
  rw [iCycles_cyclesHom, h, map_nsmul]

/-- The composition of additive chain maps. -/
def comp {N : HomologicalComplex (ModuleCat.{w''} k'') c} (ψ : AdditiveChainMap L N)
    (φ : AdditiveChainMap K L) : AdditiveChainMap K N where
  f i := (ψ.f i).comp (φ.f i)
  comm i j x := (congrArg (ψ.f j) (φ.comm i j x)).trans (ψ.comm i j _)

theorem homologyHom_comp {N : HomologicalComplex (ModuleCat.{w''} k'') c}
    (ψ : AdditiveChainMap L N) (φ : AdditiveChainMap K L) (n : ι) (x : K.homology n) :
    (ψ.comp φ).homologyHom n x = ψ.homologyHom n (φ.homologyHom n x) := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n x
  rw [homologyHom_π, homologyHom_π, homologyHom_π]
  refine congrArg _ (N.moduleCat_iCycles_injective n ?_)
  rw [iCycles_cyclesHom, iCycles_cyclesHom, iCycles_cyclesHom]
  rfl

/-- Naturality of the induced homomorphisms. -/
theorem homologyHom_naturality {K' : HomologicalComplex (ModuleCat.{w} k) c}
    {L' : HomologicalComplex (ModuleCat.{w'} k') c} (φ' : AdditiveChainMap K' L') (a : K ⟶ K')
    (b : L ⟶ L') (h : ∀ i x, φ'.f i (a.f i x) = b.f i (φ.f i x)) (n : ι) (x : K.homology n) :
    φ'.homologyHom n (homologyMap a n x) = homologyMap b n (φ.homologyHom n x) := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n x
  rw [homologyHom_π, moduleCat_homologyMap_homologyπ, moduleCat_homologyMap_homologyπ,
    homologyHom_π]
  refine congrArg _ (L'.moduleCat_iCycles_injective n ?_)
  rw [iCycles_cyclesHom, moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply,
    iCycles_cyclesHom, h]

/-- A bijective additive chain map induces isomorphisms on homology. -/
theorem bijective_homologyHom (h : ∀ i, Function.Bijective (φ.f i)) (n : ι) :
    Function.Bijective (φ.homologyHom n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n x
    rw [homologyHom_π] at hx
    obtain ⟨y, hy⟩ := (L.moduleCat_homologyπ_eq_zero_iff rfl _).1 hx
    obtain ⟨y', rfl⟩ := (h _).2 y
    refine (K.moduleCat_homologyπ_eq_zero_iff rfl _).2 ⟨y', ?_⟩
    refine K.moduleCat_iCycles_injective n ((h n).1 ?_)
    have h1 := congrArg (L.iCycles n) hy
    rw [moduleCat_iCycles_toCycles_apply, iCycles_cyclesHom] at h1
    rw [moduleCat_iCycles_toCycles_apply, φ.comm, h1]
  · intro y
    obtain ⟨w, rfl⟩ := L.moduleCat_homologyπ_surjective n y
    obtain ⟨x, hx⟩ := (h n).2 (L.iCycles n w)
    have hd : K.d n (c.next n) x = 0 := (h (c.next n)).1 (by
      rw [φ.comm, hx, map_zero]
      exact L.moduleCat_d_iCycles_apply n _ w)
    refine ⟨K.homologyπ n (K.moduleCatCyclesMk x _ rfl hd), ?_⟩
    rw [homologyHom_π]
    refine congrArg _ (L.moduleCat_iCycles_injective n ?_)
    rw [iCycles_cyclesHom, iCycles_moduleCatCyclesMk, hx]

/-- If the multiplication by `m` is bijective in every degree of a complex, then it is bijective on
the homology groups. -/
theorem bijective_nsmul_homology (K : HomologicalComplex (ModuleCat.{w} k) c) (m : ℕ)
    (h : ∀ i, Function.Bijective fun x : K.X i => m • x) (n : ι) :
    Function.Bijective fun x : K.homology n => m • x := by
  let φ : AdditiveChainMap K K :=
    { f := fun i => nsmulAddMonoidHom m, comm := fun i j x => (map_nsmul (K.d i j).hom m x).symm }
  have h1 := φ.bijective_homologyHom h n
  have h2 : ⇑(φ.homologyHom n) = fun x => m • x :=
    funext (homologyHom_eq_nsmul φ m (fun _ _ => rfl) n)
  rwa [h2] at h1

/-- **Compatibility with the connecting homomorphisms** of short exact sequences of complexes. -/
theorem homologyHom_δ {S : ShortComplex (HomologicalComplex (ModuleCat.{w} k) c)}
    {S' : ShortComplex (HomologicalComplex (ModuleCat.{w'} k') c)} (hS : S.ShortExact)
    (hS' : S'.ShortExact) (φ₁ : AdditiveChainMap S.X₁ S'.X₁) (φ₂ : AdditiveChainMap S.X₂ S'.X₂)
    (φ₃ : AdditiveChainMap S.X₃ S'.X₃) (hf : ∀ i x, φ₂.f i (S.f.f i x) = S'.f.f i (φ₁.f i x))
    (hg : ∀ i x, φ₃.f i (S.g.f i x) = S'.g.f i (φ₂.f i x)) (i j : ι) (hij : c.Rel i j)
    (x : S.X₃.homology i) :
    φ₁.homologyHom j (hS.δ i j hij x) = hS'.δ i j hij (φ₃.homologyHom i x) := by
  obtain ⟨z₃, rfl⟩ := S.X₃.moduleCat_homologyπ_surjective i x
  have hd := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS
  obtain ⟨x₂, hx₂⟩ := (ModuleCat.epi_iff_surjective _).1 (hd i).epi_g (S.X₃.iCycles i z₃)
  have h0 : S.g.f j (S.X₂.d i j x₂) = 0 := by
    refine (Hom.comm_apply S.g i j x₂).symm.trans ?_
    exact (congrArg (S.X₃.d i j) hx₂).trans (S.X₃.moduleCat_d_iCycles_apply i j z₃)
  obtain ⟨x₁, hx₁⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hd j).exact _ h0
  have hx₁ : S.f.f j x₁ = S.X₂.d i j x₂ := hx₁
  have hd₁ : S.X₁.d j (c.next j) x₁ = 0 :=
    (ModuleCat.mono_iff_injective _).1 (hd (c.next j)).mono_f (by
      refine (Hom.comm_apply S.f j _ x₁).symm.trans ?_
      rw [hx₁]
      refine Eq.trans ?_ (map_zero _).symm
      exact ConcreteCategory.congr_hom (S.X₂.d_comp_d i j _) x₂)
  let z₁ := S.X₁.moduleCatCyclesMk x₁ _ rfl hd₁
  have hz₁ : S.X₁.iCycles j z₁ = x₁ := iCycles_moduleCatCyclesMk _ _ _ _ _ _
  have e1 := hS.moduleCat_δ_homologyπ i j hij z₃ x₂ hx₂ z₁ ((congrArg _ hz₁).trans hx₁)
  have e2 := hS'.moduleCat_δ_homologyπ i j hij (φ₃.cyclesHom i z₃) (φ₂.f i x₂)
    (((hg i x₂).symm.trans (congrArg (φ₃.f i) hx₂)).trans (φ₃.iCycles_cyclesHom i z₃).symm)
    (φ₁.cyclesHom j z₁) (by
      refine (congrArg (S'.f.f j) (φ₁.iCycles_cyclesHom j z₁)).trans ?_
      rw [hz₁]
      exact (hf j x₁).symm.trans ((congrArg (φ₂.f j) hx₁).trans (φ₂.comm i j x₂)))
  refine (congrArg (φ₁.homologyHom j) e1).trans ?_
  rw [homologyHom_π]
  refine e2.symm.trans ?_
  rw [homologyHom_π]

end AdditiveChainMap

end TopComb
