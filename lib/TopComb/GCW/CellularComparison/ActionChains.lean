module

public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TopComb.GCW.CellularChains
public import TopComb.GCW.CellularComparison.CycleClasses

/-!
# An equivariant chain map from cellular to singular chains

Let `(C, D)` be a relative CW complex on which a monoid `G` acts by cellular maps, and suppose
that the cellular chain groups `Hₙ(Xₙ, Xₙ₋₁; R)` are projective representations of `G`, for
instance because `G` acts freely on the cells. The main result
`TopComb.exists_cellularToSingular` is a `G`-equivariant chain map from the cellular chains to the
relative singular chains `S(C, D; R)` which induces the comparison isomorphism
`TauCeti.cellularSingularHomologyIso` on homology.

The chain map is constructed by induction on skeleta: `f_n : Cₙ → Sₙ(Xₙ, D)` sends a cellular chain
`c ∈ Hₙ(Xₙ, Xₙ₋₁)` to a singular chain which is a cycle relative to `Xₙ₋₁` with class `c`, and
`∂ f_{n+1} = f_n ∂`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex TauCeti

universe u

namespace TopComb

section PairAction

theorem singularChainComplexMap_id_eq (P : TopPair.{u}) {A : Type*} [Category* A] [Preadditive A]
    [HasCoproducts.{u} A] (M : A) :
    TopPair.singularChainComplexMap (𝟙 P) M = 𝟙 _ := by
  simp [TopPair.singularChainComplexMap]

theorem singularChainComplexMap_comp_eq {P Q S : TopPair.{u}} (f : P ⟶ Q) (g : Q ⟶ S) {A : Type*}
    [Category* A] [Preadditive A] [HasCoproducts.{u} A] (M : A) :
    TopPair.singularChainComplexMap (f ≫ g) M =
      TopPair.singularChainComplexMap f M ≫ TopPair.singularChainComplexMap g M := by
  simp [TopPair.singularChainComplexMap]

/-- An action of a monoid `G` on a pair of spaces by maps of pairs. -/
structure PairAction (G : Type u) [Monoid G] (P : TopPair.{u}) where
  /-- The translation by `g`. -/
  toHom : G → (P ⟶ P)
  map_one : toHom 1 = 𝟙 P
  map_mul (g h : G) : toHom (g * h) = toHom h ≫ toHom g

variable {G : Type u} [Monoid G] {P : TopPair.{u}} (σ : PairAction G P) (R : Type u) [Ring R]

/-- The representation on the relative singular chains of a pair with an action of `G`. -/
def pairActionRepresentation (n : ℕ) :
    Representation R G ((P.singularChainComplex (ModuleCat.of R R)).X n) where
  toFun g := ((TopPair.singularChainComplexMap (σ.toHom g) (ModuleCat.of R R)).f n).hom
  map_one' := by
    rw [σ.map_one, singularChainComplexMap_id_eq]
    rfl
  map_mul' g h := by
    rw [σ.map_mul, singularChainComplexMap_comp_eq]
    rfl

/-- The boundary as a map of representations. -/
def pairActionDifferential (n : ℕ) : Rep.of (pairActionRepresentation σ R (n + 1)) ⟶
    Rep.of (pairActionRepresentation σ R n) :=
  Rep.ofHom
    { toLinearMap := ((P.singularChainComplex (ModuleCat.of R R)).d (n + 1) n).hom
      isIntertwining' := fun g => LinearMap.ext fun x => ConcreteCategory.congr_hom
        ((TopPair.singularChainComplexMap (σ.toHom g) (ModuleCat.of R R)).comm (n + 1) n) x }

/-- The relative singular chains of a pair with an action of `G`, as a chain complex of
representations. -/
def pairActionComplex : ChainComplex (Rep R G) ℕ :=
  ChainComplex.of (fun n => Rep.of (pairActionRepresentation σ R n))
    (pairActionDifferential σ R) fun n => by
      ext x
      exact ConcreteCategory.congr_hom
        ((P.singularChainComplex (ModuleCat.of R R)).d_comp_d (n + 2) (n + 1) n) x

theorem pairActionComplex_d (n : ℕ) :
    (pairActionComplex σ R).d (n + 1) n = pairActionDifferential σ R n :=
  ChainComplex.of_d (V := Rep R G) (fun n => Rep.of (pairActionRepresentation σ R n))
    (pairActionDifferential σ R) n

theorem pairActionComplex_d_apply (n : ℕ)
    (x : (P.singularChainComplex (ModuleCat.of R R)).X (n + 1)) :
    ((pairActionComplex σ R).d (n + 1) n).hom x =
      (P.singularChainComplex (ModuleCat.of R R)).d (n + 1) n x := by
  rw [pairActionComplex_d]
  rfl

/-- Forgetting the action, the complex is the relative singular chain complex. -/
def pairActionForgetIso :
    ((forget₂ (Rep R G) (ModuleCat R)).mapHomologicalComplex _).obj (pairActionComplex σ R) ≅
      P.singularChainComplex (ModuleCat.of R R) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun i j h => by
    obtain rfl : j + 1 = i := h
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (pairActionComplex_d_apply σ R j x).symm)

variable {σ} {Q : TopPair.{u}} {τ : PairAction G Q}

/-- An equivariant map of pairs induces an equivariant map of singular chains. -/
def pairActionMap (φ : P ⟶ Q) (hφ : ∀ g, σ.toHom g ≫ φ = φ ≫ τ.toHom g) :
    pairActionComplex σ R ⟶ pairActionComplex τ R :=
  ChainComplex.ofHom
    (fun n => Rep.ofHom
      { toLinearMap := ((TopPair.singularChainComplexMap φ (ModuleCat.of R R)).f n).hom
        isIntertwining' := fun g => LinearMap.ext fun x => by
          have h := congrArg (fun φ => TopPair.singularChainComplexMap φ (ModuleCat.of R R)) (hφ g)
          simp only [singularChainComplexMap_comp_eq] at h
          exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) x })
    fun n => by
      rw [pairActionComplex_d, pairActionComplex_d]
      ext x
      exact ConcreteCategory.congr_hom
        ((TopPair.singularChainComplexMap φ (ModuleCat.of R R)).comm (n + 1) n) x

theorem pairActionMap_apply (φ : P ⟶ Q) (hφ : ∀ g, σ.toHom g ≫ φ = φ ≫ τ.toHom g) (n : ℕ)
    (x : (P.singularChainComplex (ModuleCat.of R R)).X n) :
    ((pairActionMap R φ hφ).f n).hom x =
      (TopPair.singularChainComplexMap φ (ModuleCat.of R R)).f n x :=
  rfl

end PairAction

section Lift

/-- A sequence constructed by recursion from an existence statement for each step. -/
theorem exists_sequence {A : ℕ → Type*} {P : ∀ n, A n → Prop} {Q : ∀ n, A n → A (n + 1) → Prop}
    (h0 : ∃ a, P 0 a) (hs : ∀ n a, P n a → ∃ b, P (n + 1) b ∧ Q n a b) :
    ∃ F : ∀ n, {a // P n a}, ∀ n, Q n (F n).1 (F (n + 1)).1 := by
  choose b hb using hs
  exact ⟨fun n => n.rec ⟨h0.choose, h0.choose_spec⟩ fun n a => ⟨b n a.1 a.2, (hb n a.1 a.2).1⟩,
    fun n => (hb n _ _).2⟩

variable {G R : Type u} [Monoid G] [Ring R]

/-- An equivariant map out of a projective representation with values in a prescribed invariant
submodule of pairs. -/
theorem exists_hom_of_submodule {V W : Rep R G} [Projective V] (S : Submodule R (W × V))
    (hG : ∀ g w v, (w, v) ∈ S → (W.ρ g w, V.ρ g v) ∈ S) (hS : ∀ v, ∃ w, (w, v) ∈ S) :
    ∃ f : V ⟶ W, ∀ v, (f.hom v, v) ∈ S := by
  let r : Representation R G S :=
    { toFun := fun g => ((W.ρ g).prodMap (V.ρ g)).restrict fun x hx => hG g x.1 x.2 hx
      map_one' := LinearMap.ext fun x => Subtype.ext (Prod.ext
        (LinearMap.congr_fun (map_one W.ρ) x.1.1) (LinearMap.congr_fun (map_one V.ρ) x.1.2))
      map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (Prod.ext
        (LinearMap.congr_fun (map_mul W.ρ g h) x.1.1)
        (LinearMap.congr_fun (map_mul V.ρ g h) x.1.2)) }
  let p₁ : Rep.of r ⟶ W := Rep.ofHom
    { toLinearMap := LinearMap.fst R W V ∘ₗ S.subtype
      isIntertwining' := fun _ => rfl }
  let p₂ : Rep.of r ⟶ V := Rep.ofHom
    { toLinearMap := LinearMap.snd R W V ∘ₗ S.subtype
      isIntertwining' := fun _ => rfl }
  have : Epi p₂ := (Rep.epi_iff_surjective p₂).2 fun v => by
    obtain ⟨w, hw⟩ := hS v
    exact ⟨⟨(w, v), hw⟩, rfl⟩
  refine ⟨Projective.factorThru (𝟙 V) p₂ ≫ p₁, fun v => ?_⟩
  have h : p₂.hom ((Projective.factorThru (𝟙 V) p₂).hom v) = v :=
    congrArg (fun φ : V ⟶ V => φ.hom v) (Projective.factorThru_comp (𝟙 V) p₂)
  have h2 := ((Projective.factorThru (𝟙 V) p₂).hom v).2
  have h3 : ((Projective.factorThru (𝟙 V) p₂).hom v).1.2 = v := h
  have h4 : ((Projective.factorThru (𝟙 V) p₂ ≫ p₁).hom v, v) =
      ((Projective.factorThru (𝟙 V) p₂).hom v).1 := Prod.ext rfl h3.symm
  exact Set.mem_of_eq_of_mem h4 h2

end Lift

section Cellular

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {G : Type u} [Monoid G] (ρ : G → (TopCat.of C ⟶ TopCat.of C))
  (hcell : ∀ g, IsCellular C C (ρ g))
  (hone : ρ 1 = 𝟙 _) (hmul : ∀ g h, ρ (g * h) = ρ h ≫ ρ g)
  (R : Type u) [Ring R]

/-- The action on the pairs `(Xₙ, D)`. -/
def basePairAction (n : ℕ) : PairAction G (skeletonBasePair C n) where
  toHom g := skeletonBasePairMap C C (hcell g) n
  map_one := by
    simp only [hone, skeletonBasePairMap_id]
  map_mul g h := by
    simpa only [hmul] using skeletonBasePairMap_comp C C (hcell h) C (hcell g) n

/-- The action on the pair `(C, D)`. -/
def complexPairAction : PairAction G (complexBasePair C) where
  toHom g := complexBasePairMap C C (hcell g)
  map_one := by
    simp only [hone, complexBasePairMap_id]
  map_mul g h := by
    simpa only [hmul] using complexBasePairMap_comp C C (hcell h) C (hcell g)

/-- The relative singular chains `S(C, D; R)` as a complex of representations. -/
abbrev singularActionComplex : ChainComplex (Rep R G) ℕ :=
  pairActionComplex (complexPairAction C ρ hcell hone hmul) R

/-- The underlying complex of modules of the cellular chains is the cellular chain complex. -/
def relCellularForgetIso :
    ((forget₂ (Rep R G) (ModuleCat R)).mapHomologicalComplex _).obj
        (relCellularActionComplex C ρ hcell hone hmul R) ≅
      cellularChainComplex C (ModuleCat.of R R) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => eqToIso (cellularChainComplex_X C (ModuleCat.of R R) n).symm) fun i j h => by
      obtain rfl : j + 1 = i := h
      have hd : (forget₂ (Rep R G) (ModuleCat R)).map
          ((relCellularActionComplex C ρ hcell hone hmul R).d (j + 1) j) =
          cellularDifferential C (ModuleCat.of R R) j := by
        rw [relCellularActionComplex_d]
        rfl
      change eqToHom (cellularChainComplex_X C (ModuleCat.of R R) (j + 1)).symm ≫ _ =
        (forget₂ (Rep R G) (ModuleCat R)).map
          ((relCellularActionComplex C ρ hcell hone hmul R).d (j + 1) j) ≫
          eqToHom (cellularChainComplex_X C (ModuleCat.of R R) j).symm
      rw [hd, cellularChainComplex_d, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl

/-- The relative singular chains of `(Xₙ, D)`. -/
abbrev baseChains (n : ℕ) : ChainComplex (ModuleCat R) ℕ :=
  (skeletonBasePair C n).singularChainComplex (ModuleCat.of R R)

/-- The projection `S(Xₙ, D) → S(Xₙ, Xₙ₋₁)`. -/
abbrev baseChainsProj (n : ℕ) :
    baseChains C R n ⟶ (skeletonPair C n).singularChainComplex (ModuleCat.of R R) :=
  TopPair.singularChainComplexMap (skeletonBasePairToSkeletonPair C n) (ModuleCat.of R R)

/-- The cellular chains as a complex of representations. -/
local notation "𝐂" => relCellularActionComplex C ρ hcell hone hmul R

/-- The relative singular chains of `(Xₙ, D)` as a complex of representations. -/
local notation "𝐅" n => pairActionComplex (basePairAction C ρ hcell hone hmul n) R

theorem relCellular_d_apply (n : ℕ)
    (c : (cellularChainGroup C (ModuleCat.of R R) (n + 1) : ModuleCat R)) :
    ((𝐂).d (n + 1) n).hom c = cellularDifferential C (ModuleCat.of R R) n c := by
  rw [relCellularActionComplex_d]
  rfl

/-- The representing chains in degree `n`: every cellular chain `c` is represented by the chain
`f c` relative to `Xₙ₋₁`, and `f` sends cellular cycles to cycles relative to `D`. -/
structure IsCellularStage (n : ℕ) (f : (𝐂).X n ⟶ (𝐅 n).X n) : Prop where
  represents (c : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R)) :
    IsCycleOfClass ((skeletonPair C n).singularChainComplex (ModuleCat.of R R)) n
      ((baseChainsProj C R n).f n (f.hom c)) c
  cycle (m : ℕ) (c : (𝐂).X n) (hc : ((𝐂).d n m).hom c = 0) :
    (baseChains C R n).d n m (f.hom c) = 0

variable {C ρ hcell hone hmul R}

/-- A chain which represents `c` relative to `Xₙ₋₁` and is a cycle relative to `D` represents a
lift of `c` to `Hₙ(Xₙ, D)`. -/
theorem IsCellularStage.exists_class {n : ℕ} {f : (𝐂).X n ⟶ (𝐅 n).X n}
    (hf : IsCellularStage C ρ hcell hone hmul R n f)
    (c : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R))
    (hc : ∀ m, ((𝐂).d n m).hom c = 0) :
    ∃ a, IsCycleOfClass (baseChains C R n) n (f.hom c) a ∧
      (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSkeletonPair C n)
        (ModuleCat.of R R) n a = c := by
  obtain ⟨a, ha⟩ := exists_isCycleOfClass fun m => hf.cycle m c (hc m)
  exact ⟨a, ha, (ha.map (baseChainsProj C R n)).unique (hf.represents c)⟩

theorem injective_baseToSkeleton (n : ℕ) : Function.Injective
    ((skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSkeletonPair C n)
      (ModuleCat.of R R) n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem baseAction_proj (n : ℕ) (g : G) (z : (𝐅 n).X n) :
    (baseChainsProj C R n).f n (((𝐅 n).X n).ρ g z) =
      (TopPair.singularChainComplexMap (skeletonPairMap C C (hcell g) n) (ModuleCat.of R R)).f n
        ((baseChainsProj C R n).f n z) := by
  have h := congrArg (fun φ => TopPair.singularChainComplexMap φ (ModuleCat.of R R))
    (skeletonBasePairMap_comp_toSkeletonPair C C (hcell g) n)
  simp only [singularChainComplexMap_comp_eq] at h
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) z

/-- The action on cellular chains preserves the representing chains. -/
theorem isCycleOfClass_smul (n : ℕ) (g : G) {z : (𝐅 n).X n}
    {c : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R)}
    (h : IsCycleOfClass ((skeletonPair C n).singularChainComplex (ModuleCat.of R R)) n
      ((baseChainsProj C R n).f n z) c) :
    IsCycleOfClass ((skeletonPair C n).singularChainComplex (ModuleCat.of R R)) n
      ((baseChainsProj C R n).f n (((𝐅 n).X n).ρ g z)) (((𝐂).X n).ρ g c) := by
  have h1 : (((𝐂).X n).ρ g c :) =
      TopPair.singularHomologyMap (skeletonPairMap C C (hcell g) n) (ModuleCat.of R R) n c :=
    ConcreteCategory.congr_hom (cellularChainGroupMap_def C C (hcell g) (ModuleCat.of R R) n) c
  rw [baseAction_proj, h1]
  exact h.map _

/-- Representing chains in degree zero. -/
theorem exists_stage_zero [Projective ((𝐂).X 0)] :
    ∃ f, IsCellularStage C ρ hcell hone hmul R 0 f := by
  obtain ⟨f, hf⟩ := exists_hom_of_submodule (V := (𝐂).X 0) (W := (𝐅 0).X 0)
    (cycleOfClassSubmodule ((skeletonPair C 0).singularChainComplex (ModuleCat.of R R)) 0
      ((baseChainsProj C R 0).f 0).hom) (fun g w v h => isCycleOfClass_smul 0 g h) fun v => by
      obtain ⟨z, hz⟩ := exists_cycleOfClass (K := (skeletonPair C 0).singularChainComplex
        (ModuleCat.of R R)) (i := 0) v
      refine ⟨z, ?_⟩
      have h : baseChainsProj C R 0 = 𝟙 _ := by
        rw [baseChainsProj, skeletonBasePairToSkeletonPair_zero]
        exact singularChainComplexMap_id_eq _ _
      change IsCycleOfClass _ _ ((baseChainsProj C R 0).f 0 z) _
      rw [h]
      exact hz
  refine ⟨f, hf, fun m c _ => ?_⟩
  rw [(baseChains C R 0).shape 0 m (by simp)]
  rfl

variable (C ρ hcell hone hmul R) in
/-- The inclusion `S(Xₙ, D) → S(Xₙ₊₁, D)`. -/
def baseSucc (n : ℕ) : (𝐅 n) ⟶ (𝐅 (n + 1)) :=
  pairActionMap R (skeletonBasePairToSucc C n) fun g => by
    rw [← skeletonBasePairInclusion_succ]
    exact skeletonBasePairMap_comp_inclusion C C (hcell g) n.le_succ

/-- **The inductive step**: representing chains in degree `n` extend to degree `n + 1`, with
`∂ f' = f ∂`. -/
theorem exists_stage_succ {n : ℕ} [Projective ((𝐂).X (n + 1))] {f : (𝐂).X n ⟶ (𝐅 n).X n}
    (hf : IsCellularStage C ρ hcell hone hmul R n f) :
    ∃ f', IsCellularStage C ρ hcell hone hmul R (n + 1) f' ∧
      f' ≫ (𝐅 (n + 1)).d (n + 1) n =
        (𝐂).d (n + 1) n ≫ f ≫ (baseSucc C ρ hcell hone hmul R n).f n := by
  let t := (𝐂).d (n + 1) n ≫ f ≫ (baseSucc C ρ hcell hone hmul R n).f n
  let S₂ : Submodule R ((𝐅 (n + 1)).X (n + 1) × (𝐂).X (n + 1)) :=
    LinearMap.eqLocus (((𝐅 (n + 1)).d (n + 1) n).hom.toLinearMap ∘ₗ LinearMap.fst R _ _)
      (t.hom.toLinearMap ∘ₗ LinearMap.snd R _ _)
  obtain ⟨f', hf'⟩ := exists_hom_of_submodule (V := (𝐂).X (n + 1)) (W := (𝐅 (n + 1)).X (n + 1))
    (cycleOfClassSubmodule ((skeletonPair C (n + 1)).singularChainComplex (ModuleCat.of R R))
      (n + 1) ((baseChainsProj C R (n + 1)).f (n + 1)).hom ⊓ S₂) (fun g w v h => by
    refine ⟨isCycleOfClass_smul (n + 1) g h.1, ?_⟩
    have h1 := LinearMap.congr_fun (((𝐅 (n + 1)).d (n + 1) n).hom.isIntertwining' g) w
    have h2 := LinearMap.congr_fun (t.hom.isIntertwining' g) v
    exact h1.trans ((congrArg (((𝐅 (n + 1)).X n).ρ g) h.2).trans h2.symm)) fun c => by
      have hdd : ∀ m, ((𝐂).d n m).hom (((𝐂).d (n + 1) n).hom c) = 0 := fun m =>
        congrArg (fun φ => φ.hom c) ((𝐂).d_comp_d (n + 1) n m)
      obtain ⟨a, ha, ha'⟩ := hf.exists_class (((𝐂).d (n + 1) n).hom c) hdd
      have ha2 : a = skeletonBaseTripleδ C (ModuleCat.of R R) n c := by
        refine injective_baseToSkeleton n (ha'.trans ?_)
        refine (relCellular_d_apply C ρ hcell hone hmul R n c).trans ?_
        exact ConcreteCategory.congr_hom
          (cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap C
            (ModuleCat.of R R) n) c
      rw [ha2, skeletonBaseTripleδ_def, TopTriple.singularHomologyδ_def _ _ (n + 1) n rfl] at ha
      obtain ⟨z, hz, hz'⟩ := exists_isCycleOfClass_of_δ
        ((skeletonBaseTriple C n).shortExact_singularChainComplexShortComplex (ModuleCat.of R R))
        (n + 1) n (by simp) c ha
      refine ⟨z, ?_, ?_⟩
      · change IsCycleOfClass _ _ ((baseChainsProj C R (n + 1)).f (n + 1) z) c
        rw [baseChainsProj, skeletonBasePairToSkeletonPair_succ]
        exact hz'
      · refine (pairActionComplex_d_apply _ R n z).trans (hz.trans ?_)
        exact congrArg (fun φ => (TopPair.singularChainComplexMap φ (ModuleCat.of R R)).f n
          (f.hom (((𝐂).d (n + 1) n).hom c))) (skeletonBasePairToSucc_def C n).symm
  refine ⟨f', ⟨fun c => (hf' c).1, fun m c hc => ?_⟩, ?_⟩
  · by_cases hm : m = n
    · subst hm
      refine (pairActionComplex_d_apply (basePairAction C ρ hcell hone hmul _) R m _).symm.trans ?_
      refine (hf' c).2.trans ?_
      change ((baseSucc C ρ hcell hone hmul R m).f m).hom
        (f.hom (((𝐂).d (m + 1) m).hom c)) = 0
      rw [hc]
      exact (congrArg _ (map_zero f.hom.toLinearMap)).trans
        (map_zero ((baseSucc C ρ hcell hone hmul R m).f m).hom.toLinearMap)
    · rw [(baseChains C R (n + 1)).shape (n + 1) m (by simpa using hm)]
      rfl
  · ext c
    exact (hf' c).2

variable (C ρ hcell hone hmul R) in
/-- The inclusion `S(Xₙ, D) → S(C, D)`. -/
def baseToComplex (n : ℕ) : (𝐅 n) ⟶ singularActionComplex C ρ hcell hone hmul R :=
  pairActionMap R (skeletonBasePairToComplex C n) fun g =>
    skeletonBasePairMap_comp_toComplex C C (hcell g) n

variable (C ρ hcell hone hmul R) in
theorem baseSucc_toComplex (n : ℕ) :
    baseSucc C ρ hcell hone hmul R n ≫ baseToComplex C ρ hcell hone hmul R (n + 1) =
      baseToComplex C ρ hcell hone hmul R n := by
  ext m x
  have h := skeletonBasePairInclusion_comp_toComplex C n.le_succ
  rw [skeletonBasePairInclusion_succ] at h
  have h' := congrArg (fun φ => TopPair.singularChainComplexMap φ (ModuleCat.of R R)) h
  simp only [singularChainComplexMap_comp_eq] at h'
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h' m) x

variable (C ρ hcell hone hmul R) in
/-- **An equivariant chain map from cellular to singular chains**: if the cellular chain groups are
projective representations, there is an equivariant chain map
`φ : C_*(C, D; R) → S(C, D; R)` such that, for every cellular cycle `c`, the class of `φ c` is the
image of the class of `c` under the comparison isomorphism. -/
theorem exists_cellularToSingular (hproj : ∀ n, Projective ((𝐂).X n)) :
    ∃ φ : 𝐂 ⟶ singularActionComplex C ρ hcell hone hmul R,
      ∀ (n : ℕ) (y : (cellularChainComplex C (ModuleCat.of R R)).cycles n),
        IsCycleOfClass ((complexBasePair C).singularChainComplex (ModuleCat.of R R)) n
          ((φ.f n).hom ((relCellularForgetIso C ρ hcell hone hmul R).inv.f n
            ((cellularChainComplex C (ModuleCat.of R R)).iCycles n y)))
          ((cellularSingularHomologyIso C (ModuleCat.of R R) n).hom
            ((cellularChainComplex C (ModuleCat.of R R)).homologyπ n y)) := by
  obtain ⟨F, hF⟩ : ∃ F : ∀ n, {f // IsCellularStage C ρ hcell hone hmul R n f},
      ∀ n, (F (n + 1)).1 ≫ (𝐅 (n + 1)).d (n + 1) n =
        (𝐂).d (n + 1) n ≫ (F n).1 ≫ (baseSucc C ρ hcell hone hmul R n).f n :=
    exists_sequence (A := fun n => (𝐂).X n ⟶ (𝐅 n).X n)
      (P := IsCellularStage C ρ hcell hone hmul R)
      (Q := fun n f f' => f' ≫ (𝐅 (n + 1)).d (n + 1) n =
        (𝐂).d (n + 1) n ≫ f ≫ (baseSucc C ρ hcell hone hmul R n).f n) exists_stage_zero
      fun n f hf => exists_stage_succ hf
  refine ⟨ChainComplex.ofHom (fun n => (F n).1 ≫ (baseToComplex C ρ hcell hone hmul R n).f n)
    fun n => ?_, fun n y => ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg ((F (n + 1)).1 ≫ ·)
      ((baseToComplex C ρ hcell hone hmul R (n + 1)).comm (n + 1) n)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hF n)).trans ?_)
    rw [Category.assoc, Category.assoc, ← HomologicalComplex.comp_f, baseSucc_toComplex]
  · let κ := relCellularForgetIso C ρ hcell hone hmul R
    let c := κ.inv.f n ((cellularChainComplex C (ModuleCat.of R R)).iCycles n y)
    have hc : ∀ m, ((𝐂).d n m).hom c = 0 := fun m => by
      have h1 := ConcreteCategory.congr_hom (κ.inv.comm n m)
        ((cellularChainComplex C (ModuleCat.of R R)).iCycles n y)
      refine h1.trans ?_
      have h2 := ConcreteCategory.congr_hom
        ((cellularChainComplex C (ModuleCat.of R R)).iCycles_d n m) y
      exact (congrArg (κ.inv.f m) h2).trans (map_zero _)
    obtain ⟨a, ha, ha'⟩ := (F n).2.exists_class c hc
    have h3 : a = (cellularCyclesIso C (ModuleCat.of R R) n).hom y := by
      refine injective_baseToSkeleton n (ha'.trans ?_)
      have h6 := ConcreteCategory.congr_hom
        (cellularCyclesIso_inv_comp_iCycles C (ModuleCat.of R R) n)
        ((cellularCyclesIso C (ModuleCat.of R R) n).hom y)
      have h7 := ConcreteCategory.congr_hom (cellularCyclesIso C (ModuleCat.of R R) n).hom_inv_id y
      have h8 : (cellularChainComplex C (ModuleCat.of R R)).iCycles n y =
          (cellularChainComplex C (ModuleCat.of R R)).iCycles n
            ((cellularCyclesIso C (ModuleCat.of R R) n).inv
              ((cellularCyclesIso C (ModuleCat.of R R) n).hom y)) :=
        congrArg _ h7.symm
      refine (congrArg (κ.inv.f n) (h8.trans h6)).trans ?_
      exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom κ.hom_inv_id n) _
    have h4 := ha.map (TopPair.singularChainComplexMap (skeletonBasePairToComplex C n)
      (ModuleCat.of R R))
    have h5 := ConcreteCategory.congr_hom
      (homologyπ_comp_cellularSingularHomologyIso_hom C (ModuleCat.of R R) n) y
    rw [h3] at h4
    exact h5.symm ▸ h4

end Cellular

end TopComb
