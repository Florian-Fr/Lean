module

public import TopComb.Index.FreeActionJoin
public import TopComb.Volovikov.GroupJoinMaps
public import TopComb.Volovikov.Representation
public import TopComb.Dimension.Sphere
public import TopComb.Basic.AverageGroup

@[expose] public section

/-!
# Genus of zero sets of elementary abelian representations

A zero set cannot have genus at most the dimension of an auxiliary
nontrivial-isotypic representation if the sum of the two representation
dimensions is no greater than the connectivity bound of the domain.
This follows from the join model of genus, equivariant extension, and
Volovikov's representation-sphere obstruction.
-/

noncomputable section

open Set Module TopologicalSpace Metric
namespace TopComb

/-- The invariant zero set of a map equivariant for a linear representation. -/
def representationZeros {G X V : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V)
    (f : X → V) (heq : ∀ (g : G) (x : X), f (g • x) = ρ g (f x)) : SubMulAction G X where
  carrier := {x | f x = 0}
  smul_mem' g x hx := by
    change f (g • x) = 0
    rw [heq, show f x = 0 from hx, map_zero]

/-- A genus bound on the zero set of an equivariant map produces another
equivariant map, nonvanishing on that zero set, into any isometric
representation of the corresponding dimension. -/
theorem exists_equivariant_nonzero_on_zeros_of_genus
    {G X V U : Type} [Group G] [Fintype G]
    [TopologicalSpace X] [NormalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U]
    (ρ : Representation ℝ G V) (τ : Representation ℝ G U) (hτ : ∀ g u, ‖τ g u‖ = ‖u‖)
    {f : X → V} (hf : Continuous f)
    (hfe : ∀ (g : G) (x : X), f (g • x) = ρ g (f x))
    (hgen : GroupGenus.GenusLE G (representationZeros ρ f hfe) (finrank ℝ U)) :
    ∃ F : X → U, Continuous F ∧ (∀ g x, F (g • x) = τ g (F x)) ∧
      ∀ x, f x = 0 → F x ≠ 0 := by
  classical
  let Z := representationZeros ρ f hfe
  have hZ : IsClosed (Z : Set X) := isClosed_eq hf continuous_const
  have : NormalSpace Z := hZ.isClosedEmbedding_subtypeVal.normalSpace
  have : ContinuousConstSMul G Z :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  by_cases h0 : finrank ℝ U = 0
  · have hempty : IsEmpty Z := GroupGenus.genusLE_zero_iff.mp (h0 ▸ hgen)
    exact ⟨fun _ => 0, continuous_const, fun g _ => (map_zero (τ g)).symm,
      fun x hx => (hempty.false ⟨x, hx⟩).elim⟩
  · let Y := sphere (0 : U) 1
    let a : MulAction G Y :=
      { smul := fun g u => ⟨τ g u.1, mem_sphere_zero_iff_norm.mpr (by
          rw [hτ]; exact mem_sphere_zero_iff_norm.mp u.2)⟩
        one_smul := fun u => Subtype.ext (by change τ 1 u.1 = u.1; simp)
        mul_smul := fun g h u => Subtype.ext (by change τ (g * h) u.1 = τ g (τ h u.1); simp) }
    let _ := a
    have : ContinuousConstSMul G Y :=
      ⟨fun g => ((τ g).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨m, hm⟩ : ∃ m, finrank ℝ U = m + 1 := ⟨finrank ℝ U - 1, by omega⟩
    have hY : IsConnBelow m Y := isConnBelow_sphere_of_finrank (by omega)
    have hgen' : GroupGenus.GenusLE G Z (m + 1) := hm ▸ hgen
    obtain ⟨p, hp, hpe⟩ := hgen'.exists_map_groupDeletedJoin
    obtain ⟨q, hq, hqe⟩ := exists_map_groupDeletedJoin (G := G) hY
    let j : Z → Y := q ∘ p
    have hjc : Continuous j := hq.comp_continuous p.continuous hp
    have hje (g : G) (x : Z) : j (g • x) = g • j x := by
      change q (p (g • x)) = g • q (p x)
      rw [hpe, hqe g _ (hp x)]
    let j₀ : X → U := fun x => if hx : x ∈ Z then (j ⟨x, hx⟩).1 else 0
    have hj₀ (x : Z) : j₀ x.1 = (j x).1 := by simp [j₀]
    have hj₀c : ContinuousOn j₀ (Z : Set X) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp hjc).congr (fun x => (hj₀ x).symm)
    have hj₀e (g : G) (x : X) (hx : x ∈ Z) : j₀ (g • x) = τ g (j₀ x) := by
      rw [show j₀ (g • x) = (j (g • (⟨x, hx⟩ : Z))).1 from hj₀ (g • (⟨x, hx⟩ : Z)), hj₀ ⟨x, hx⟩, hje]
      rfl
    obtain ⟨F, hFc, -, hFe, hFj⟩ := exists_equivariant_extension_group
      (actX := fun (g : G) x => g • x) (actV := τ)
      ⟨one_smul G, mul_smul⟩ (fun g => continuous_const_smul g)
      ⟨fun u => by simp, fun g h u => by simp⟩ hZ
      (fun g x hx => Z.smul_mem g hx) (S := ⊤)
      (fun _ _ _ => Submodule.mem_top) hj₀c (fun _ _ => Submodule.mem_top) hj₀e
    refine ⟨F, hFc, hFe, fun x hx => ?_⟩
    rw [hFj x hx, hj₀ ⟨x, hx⟩]
    exact ne_zero_of_mem_sphere one_ne_zero (j ⟨x, hx⟩)

/-- The genus obstruction for an elementary abelian group: two
representations without nonzero fixed vectors, of total dimension at most
the connectivity parameter, cannot give an equivariant map to their product
without zeros. -/
theorem not_genusLE_representationZeros {p : ℕ} [Fact p.Prime]
    {G X V U : Type} [Group G] [Fintype G] [TopologicalSpace X] [NormalSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (ρ : Representation ℝ G V) (hρ : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (τ : Representation ℝ G U) (hτ : ∀ u, (∀ g, τ g u = u) → u = 0)
    (hτn : ∀ g u, ‖τ g u‖ = ‖u‖) {n : ℕ}
    (hX : IsConnBelow n X) (hn : finrank ℝ V + finrank ℝ U ≤ n)
    {f : X → V} (hf : Continuous f) (hfe : ∀ (g : G) (x : X), f (g • x) = ρ g (f x)) :
    ¬ GroupGenus.GenusLE G (representationZeros ρ f hfe) (finrank ℝ U) := by
  intro hgen
  obtain ⟨F, hFc, hFe, hFne⟩ := exists_equivariant_nonzero_on_zeros_of_genus ρ τ hτn hf hfe hgen
  have hdim : finrank ℝ (V × U) ≤ n := by simpa [Module.finrank_prod] using hn
  have hfix (z : V × U) (hz : ∀ g, (ρ.prod τ) g z = z) : z = 0 := by
    exact Prod.ext (hρ z.1 (fun g => congrArg Prod.fst (hz g)))
      (hτ z.2 (fun g => congrArg Prod.snd (hz g)))
  by_cases h0 : finrank ℝ (V × U) = 0
  · have : Subsingleton (V × U) := finrank_zero_iff.mp h0
    obtain ⟨x⟩ := hX.1
    have he : (f x, F x) = (0 : V × U) := Subsingleton.elim _ _
    exact hFne x (congrArg Prod.fst he) (congrArg Prod.snd he)
  · have hconn : IsNConnected (finrank ℝ (V × U) - 1) X := by
      apply isConnBelow_succ_iff_isNConnected.mp
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
      exact hX.mono hdim
    obtain ⟨x, hx⟩ := exists_eq_zero_of_representation hcomm hexp (ρ.prod τ) hfix hconn
      (hf.prodMk hFc) (fun g x => Prod.ext (hfe g x) (hFe g x))
    exact hFne x (congrArg Prod.fst hx) (congrArg Prod.snd hx)

end TopComb
