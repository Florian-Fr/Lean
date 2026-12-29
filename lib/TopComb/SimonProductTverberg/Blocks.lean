module

public import TopComb.SimonProductTverberg.Dimensions
public import TopComb.Index.EquivHopf.FixedSphereDegree
public import TopComb.EquivariantHomotopy.HomotopyRepLie.ProductDimension
public import TopComb.Nerve.ConvexNerve
public import TopComb.Connectivity.DeletedProduct
public import TopComb.Index.FadellHusseini.Spheres
public import TopComb.PLApprox.Map

@[expose] public section

noncomputable section

open Set Finset TopologicalSpace MulAction TopComb.Examples TopComb.FadellHusseini

namespace TopComb.SimonProductTverberg

-- Auxiliary: bound the covering dimension of the product of the antipodal spheres.
private theorem productSphere_dim (k : ℕ) (m : Fin k → ℕ) :
    HasCoveringDimLE (∀ i, Sphere (m i)) (∑ i, m i) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact hasCoveringDimLE_zero_of_subsingleton _
  | succ k ih =>
    let e : (∀ i : Fin (k + 1), Sphere (m i)) ≃ₜ
      Sphere (m 0) × (∀ i : Fin k, Sphere (m i.succ)) :=
      { toEquiv :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun z => Fin.cons z.1 z.2
          left_inv := fun x => Fin.cons_self_tail x
          right_inv := fun x => rfl }
        continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · exact continuous_fst
          · exact (continuous_apply j).comp continuous_snd }
    rw [Fin.sum_univ_succ]
    apply e.isEmbedding.hasCoveringDimLE
    exact hasCoveringDimLE_prod (EquivHopf.hasCoveringDimLE_sphere (by simp))
      (ih fun i => m i.succ)

private def faceProduct {C : Type} [Fintype C] {N : ℕ}
    (σ : C → Finset (Fin (N + 1))) : Set (C → Fin (N + 1) → ℝ) :=
  Set.pi Set.univ fun c => face (σ c)

private theorem DP_eq_union_faces {C : Type} [Fintype C] (N : ℕ) :
    DeletedProduct.DP (Fin (N + 1)) C =
      ⋃ σ : {σ : C → Finset (Fin (N + 1)) // ∀ c c', c ≠ c' → Disjoint (σ c) (σ c')},
        faceProduct σ.1 := by
  classical
  ext x
  simp only [Set.mem_iUnion, faceProduct, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro hx
    let σ : C → Finset (Fin (N + 1)) := fun c => supp (x c)
    have hσ : ∀ c c', c ≠ c' → Disjoint (σ c) (σ c') := by
      intro c c' hne
      rw [Finset.disjoint_left]
      intro v hv hv'
      exact (hx.2 c c' hne v).elim (mem_supp.1 hv) (mem_supp.1 hv')
    exact ⟨⟨σ, hσ⟩, fun c => mem_face_supp (hx.1 c)⟩
  · rintro ⟨σ, hx⟩
    refine ⟨fun c => (hx c).1, fun c c' hne v => ?_⟩
    by_contra! h
    exact Finset.disjoint_left.1 (σ.2 c c' hne)
      ((hx c).2 (mem_supp.2 h.1)) ((hx c').2 (mem_supp.2 h.2))

private theorem DP_isENR {C : Type} [Fintype C] (N : ℕ) :
    IsENR (DeletedProduct.DP (Fin (N + 1)) C) := by
  rw [DP_eq_union_faces]
  exact isENR_iUnion_of_convex (fun σ => isClosed_set_pi fun c _ => isClosed_face (σ.1 c))
    (fun σ => convex_pi fun c _ => PLApprox.convex_face (σ.1 c))

private theorem DP_compact {C : Type} [Fintype C] (N : ℕ) :
    IsCompact (DeletedProduct.DP (Fin (N + 1)) C) := by
  rw [DP_eq_union_faces]
  exact isCompact_iUnion fun σ => isCompact_univ_pi fun c => isCompact_face (σ.1 c)

instance mulActionDP (G : Type) [Group G] (N : ℕ) :
    MulAction G (DeletedProduct.DP (Fin (N + 1)) G) where
  smul g x := ⟨fun c => x.1 (g⁻¹ * c), fun c => x.2.1 _, fun c c' hne v =>
    x.2.2 _ _ (fun h => hne (mul_left_cancel h)) v⟩
  one_smul x := by
    apply Subtype.ext
    change (fun c => x.val ((1 : G)⁻¹ * c)) = x.val
    simp
  mul_smul g h x := by
    apply Subtype.ext
    change (fun c => x.val ((g*h)⁻¹ * c)) = fun c => x.val (h⁻¹ * (g⁻¹*c))
    simp [mul_assoc]

instance DP_continuous_action (G : Type) [Group G] (N : ℕ) :
    ContinuousConstSMul G (DeletedProduct.DP (Fin (N + 1)) G) where
  continuous_const_smul g := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun c => (continuous_apply (g⁻¹ * c)).comp continuous_subtype_val

/-- An equivariant map from the product of antipodal spheres to the configuration of
a power of two pairwise disjoint simplex points. -/
theorem exists_block_configuration {k N : ℕ} (m : Fin k → ℕ)
    (hN : N + 1 = (∑ i, m i) + 2 ^ k) :
    ∃ F : C((∀ i, Sphere (m i)), DeletedProduct.DP (Fin (N + 1)) (E2 k)),
      ∀ (g : E2 k) x, F (g • x) = g • F x := by
  let _ : CompactSpace (DeletedProduct.DP (Fin (N + 1)) (E2 k)) :=
    isCompact_iff_compactSpace.mp (DP_compact _)
  have hdim := productSphere_dim k m
  have hcard : Fintype.card (E2 k) = 2 ^ k := by simp [E2, ZMod.card]
  have hle : Fintype.card (E2 k) ≤ Fintype.card (Fin (N + 1)) := by rw [hcard, Fintype.card_fin, hN]; omega
  have hconn : IsConnBelow (∑ i, m i) (DeletedProduct.DP (Fin (N + 1)) (E2 k)) := by
    apply DeletedProduct.connGE_DP hle
    rw [Fintype.card_fin, hcard, hN]
    push_cast
    omega
  have hfree : ∀ x : (∀ i, Sphere (m i)), stabilizer (E2 k) x = ⊥ := by
    intro x
    ext g
    simp only [mem_stabilizer_iff, Subgroup.mem_bot]
    constructor
    · intro h
      funext i
      have hi : g i • x i = x i := congrFun h i
      apply bijective_toUnits.1
      have : FadellHusseini.toUnits (g i) = 1 := by
        rcases Int.units_eq_one_or (FadellHusseini.toUnits (g i)) with he | he
        · exact he
        · rw [FadellHusseini.smul_sphere, he] at hi
          rw [TauCeti.Sphere.neg_one_smul] at hi
          have hv : (x i : EuclideanSpace ℝ (Fin (m i + 1))) = 0 := by
            ext v
            have hv := congrArg (fun z : Sphere (m i) => (z : EuclideanSpace ℝ (Fin (m i + 1))) v) hi
            change -(x i : EuclideanSpace ℝ (Fin (m i + 1))) v =
              (x i : EuclideanSpace ℝ (Fin (m i + 1))) v at hv
            simpa using neg_eq_self.mp hv
          have hn := (x i).2
          simp [hv] at hn
      simpa using this
    · rintro rfl
      exact one_smul _ _
  obtain ⟨F, hF, _⟩ :=
    EquivHopf.exists_equivariant_extension_of_free (G := E2 k)
      (A := (∅ : Set (∀ i, Sphere (m i)))) isClosed_empty (fun _ _ h => h.elim)
      hdim (fun x _ => hfree x) (DP_isENR N) hconn
      ⟨fun x => x.2.elim, continuous_of_discreteTopology⟩ (fun _ x => x.2.elim)
  exact ⟨F, hF⟩



section Grouped
variable {k ell d : ℕ} {r n : Fin k → ℕ} {m : Fin ell → ℕ}
  (e : (Σ j : Fin k, Fin (r j)) ≃ Fin ell)

private abbrev Config (j : Fin k) :=
  C((∀ t : Fin (r j), Sphere (m (e ⟨j,t⟩))),
    DeletedProduct.DP (Fin (n j + 1)) (E2 (r j)))

private def restrictSphere (x : ∀ i, Sphere (m i)) (j : Fin k) :
    ∀ t : Fin (r j), Sphere (m (e ⟨j,t⟩)) := fun t => x (e ⟨j,t⟩)

private def restrictLabel (b : Fin ell → ZMod 2) (j : Fin k) :
    E2 (r j) := fun t => Multiplicative.ofAdd (b (e ⟨j,t⟩))

private def groupGridPoint (F : ∀ j, Config (m := m) (n := n) e j)
    (x : ∀ i, Sphere (m i)) (b : Fin ell → ZMod 2) : Ambient n :=
  fun j => (F j (restrictSphere e x j)).1 (restrictLabel e b j)

private theorem groupGridPoint_mem (F : ∀ j, Config (m := m) (n := n) e j)
    (x : ∀ i, Sphere (m i)) (b : Fin ell → ZMod 2) :
    groupGridPoint e F x b ∈ simplexProduct n :=
  fun j => (F j (restrictSphere e x j)).2.1 _

private theorem continuous_groupGridPoint (F : ∀ j, Config (m := m) (n := n) e j)
    (b : Fin ell → ZMod 2) :
    Continuous (fun x => groupGridPoint e F x b) :=
  continuous_pi fun j =>
    (continuous_apply _).comp (continuous_subtype_val.comp
      ((F j).continuous.comp (continuous_pi fun t => continuous_apply (e ⟨j,t⟩))))

private theorem groupGridPoint_update_neg (F : ∀ j, Config (m := m) (n := n) e j)
    (hF : ∀ j (g : E2 (r j)) (x : ∀ t : Fin (r j), Sphere (m (e ⟨j,t⟩))),
      F j (g • x) = g • F j x)
    (x : ∀ i, Sphere (m i)) (i : Fin ell) (b : Fin ell → ZMod 2) :
    groupGridPoint e F (Function.update x i (-x i)) b =
      groupGridPoint e F x (b + Pi.single i (1 : ZMod 2)) := by
  funext j
  let g : E2 (r j) := restrictLabel e (Pi.single i (1 : ZMod 2)) j
  have hg : restrictSphere e (Function.update x i (-x i)) j = g • restrictSphere e x j := by
    funext t
    by_cases h : e ⟨j,t⟩ = i
    · have h' : g t = Multiplicative.ofAdd (1 : ZMod 2) := by
        simp [g, restrictLabel, h]
      subst i
      simp only [restrictSphere, Function.update_self]
      change -x (e ⟨j,t⟩) = g t • x (e ⟨j,t⟩)
      rw [h', FadellHusseini.smul_sphere]
      have hu : FadellHusseini.toUnits (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by decide
      rw [hu, TauCeti.Sphere.neg_one_smul]
    · have h' : g t = 1 := by
        change Multiplicative.ofAdd ((Pi.single i (1 : ZMod 2) : Fin ell → ZMod 2) (e ⟨j,t⟩)) = 1
        simp [Pi.single_eq_of_ne h]
      simp [restrictSphere, Function.update_of_ne h, h']
  have hb : g⁻¹ * restrictLabel e b j = restrictLabel e (b + Pi.single i (1 : ZMod 2)) j := by
    funext t
    change -((Pi.single i (1 : ZMod 2) : Fin ell → ZMod 2) (e ⟨j,t⟩)) + b (e ⟨j,t⟩) =
      b (e ⟨j,t⟩) + (Pi.single i (1 : ZMod 2) : Fin ell → ZMod 2) (e ⟨j,t⟩)
    rw [ZMod.neg_eq_self_mod_two, add_comm]
  unfold groupGridPoint
  rw [hg, hF j]
  change (F j (restrictSphere e x j)).1 (g⁻¹ * restrictLabel e b j) =
    (F j (restrictSphere e x j)).1 (restrictLabel e (b + Pi.single i (1 : ZMod 2)) j)
  rw [hb]

private def groupedTestMap (F : ∀ j, Config (m := m) (n := n) e j)
    (f : Ambient n → Fin d → ℝ)
    (x : ∀ i, Sphere (m i)) (l : Fin d) (b : Fin ell → ZMod 2) : ℝ :=
  f (groupGridPoint e F x b) l -
    (2 ^ ell : ℝ)⁻¹ * ∑ c, f (groupGridPoint e F x c) l

/-- Simon's polynomial criterion for arbitrary grouped binary blocks. The equivalence
specifies a partition of the binary characters into the coordinate blocks; each factor dimension
is the block sum of sphere dimensions plus the number of parts minus one. -/
theorem exists_points_grouped_binary
    (hm : BinaryCriterion m d)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), m (e ⟨j,t⟩)) + 2 ^ r j)
    (f : Ambient n → Fin d → ℝ) (hf : ContinuousOn f (simplexProduct n)) :
    HasPoints (A := fun j => E2 (r j)) f := by
  choose F hF using fun j => exists_block_configuration
    (fun t : Fin (r j) => m (e ⟨j,t⟩)) (hn j)
  have hc (b : Fin ell → ZMod 2) (l : Fin d) :
      Continuous (fun x : (∀ i, Sphere (m i)) => f (groupGridPoint e F x b) l) :=
    (continuous_apply l).comp
      (hf.comp_continuous (continuous_groupGridPoint e F b)
        (fun x => groupGridPoint_mem e F x b))
  have hcont : Continuous (groupedTestMap e F f) :=
    continuous_pi fun l => continuous_pi fun b =>
      (hc b l).sub (continuous_const.mul (continuous_finsetSum _ fun c _ => hc c l))
  have hsum (x : ∀ i, Sphere (m i)) (l : Fin d) :
      ∑ b, groupedTestMap e F f x l b = 0 := by
    have hcard : (Fintype.card (Fin ell → ZMod 2) : ℝ) = 2 ^ ell := by simp [ZMod.card]
    simp only [groupedTestMap, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
    field_simp
    ring
  have heq (x : ∀ i, Sphere (m i)) (i : Fin ell) (l : Fin d) (b : Fin ell → ZMod 2) :
      groupedTestMap e F f (Function.update x i (-x i)) l b =
        groupedTestMap e F f x l (b + Pi.single i (1 : ZMod 2)) := by
    simp only [groupedTestMap, groupGridPoint_update_neg e F hF]
    congr 2
    exact Fintype.sum_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2))) _ _ fun _ => rfl
  have hFH : (Dickson.nonzeroForms ell ^ d * ∏ j : Fin 0, ∑ i ∈ Fin.elim0 j, MvPolynomial.X i) ∉
      Ideal.span (Set.range fun i => MvPolynomial.X i ^ (m i + 1)) := by simpa [BinaryCriterion, MassAssignments.EulerPowNotMem] using hm
  obtain ⟨x, hx, -⟩ := Products.exists_zero_regular m Fin.elim0 hFH
    (groupedTestMap e F f) (fun _ => Fin.elim0) hcont continuous_const hsum heq (fun _ _ j => j.elim0)
  refine ⟨fun j a => (F j (restrictSphere e x j)).1 a,
    fun j a => (F j (restrictSphere e x j)).2.1 a, ?_,
    fun l => (2 ^ ell : ℝ)⁻¹ * ∑ c, f (groupGridPoint e F x c) l, ?_⟩
  · intro j a b hab
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact ((F j (restrictSphere e x j)).2.2 a b hab v).elim (mem_supp.1 hv) (mem_supp.1 hv')
  · intro a
    let b : Fin ell → ZMod 2 := fun i => Multiplicative.toAdd (a (e.symm i).1 (e.symm i).2)
    have hb : ∀ j, restrictLabel e b j = a j := by
      intro j
      funext t
      change a (e.symm (e ⟨j,t⟩)).1 (e.symm (e ⟨j,t⟩)).2 = a j t
      exact congrArg (fun q : Σ j : Fin k, Fin (r j) => a q.1 q.2) (e.symm_apply_apply ⟨j,t⟩)
    funext l
    have hzero := sub_eq_zero.mp (congrFun (congrFun hx l) b)
    change f (groupGridPoint e F x b) l =
      (2 ^ ell : ℝ)⁻¹ * ∑ c, f (groupGridPoint e F x c) l at hzero
    have hgrid : groupGridPoint e F x b = fun j => (F j (restrictSphere e x j)).1 (a j) := by
      funext j
      unfold groupGridPoint
      rw [hb]
    rw [hgrid] at hzero
    exact hzero

/-- The grouped binary polynomial criterion for rectangular face families. -/
theorem admissible_grouped_binary
    (hm : BinaryCriterion m d)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), m (e ⟨j,t⟩)) + 2 ^ r j) :
    Admissible (fun j => E2 (r j)) d n :=
  fun f hf => (exists_points_grouped_binary e hm hn f hf).hasFamily

/-- Theorem 1.3 for p = 2, with arbitrary nonempty character blocks (also allowing
empty blocks). Their order and partition are specified by the equivalence e. -/
theorem admissible_grouped_geometric
    (hn : ∀ j, n j + 1 =
      (∑ t : Fin (r j), d * 2 ^ (e ⟨j,t⟩ : ℕ)) + 2 ^ r j) :
    Admissible (fun j => E2 (r j)) d n :=
  admissible_grouped_binary e (criterion_geometric d (Equiv.refl _)) hn

/-- Theorem 1.4 for arbitrary character blocks in the binary case. -/
theorem RecursiveWeights.admissible_grouped
    (hm : RecursiveWeights ell d m)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), m (e ⟨j,t⟩)) + 2 ^ r j) :
    Admissible (fun j => E2 (r j)) d n :=
  admissible_grouped_binary e (hm.criterion (Equiv.refl _)) hn

end Grouped

end TopComb.SimonProductTverberg
