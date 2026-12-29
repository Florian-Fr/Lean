module

public import TopComb.SimonProductTverberg.Blocks
public import TopComb.Index.GIndex
public import TopComb.Dimension.EpsilonMaps

@[expose] public section

/-!
# Prime-cyclic grouped rectangular Tverberg configurations

The finite test domains are products of joins of copies of the cyclic group. For each
character block, use covering dimension and connectivity to map equivariantly into
the corresponding deleted product of a simplex. This part does not use an Euler class.
-/

noncomputable section

open Set Finset TopologicalSpace MulAction

namespace TopComb.SimonProductTverberg

/-- The cyclic group of order p in multiplicative notation. -/
abbrev PrimeCyclic (p : ℕ) := Multiplicative (ZMod p)

/-- The elementary abelian group of rank r. -/
abbrev PrimeGroup (p r : ℕ) := Fin r → PrimeCyclic p

/-- The finite, free, (2m−1)-connected join model of dimension 2m. -/
abbrev PrimeDomain (p m : ℕ) := GIndex.EG (PrimeCyclic p) (2*m)

variable {p : ℕ} [NeZero p]

instance primeDomainCompact (m : ℕ) : CompactSpace (PrimeDomain p m) :=
  (GIndex.E (PrimeCyclic p) (2*m)).compactSpace_realization_of_finite_faces (Set.toFinite _)

instance primeDomainMetrizable (m : ℕ) : MetrizableSpace (PrimeDomain p m) :=
  ((GIndex.E (PrimeCyclic p) (2*m)).isClosedEmbedding_realization_coe
    (Set.toFinite _)).isEmbedding.metrizableSpace

instance primeDomainSecondCountable (m : ℕ) :
    SecondCountableTopology (PrimeDomain p m) :=
  ((GIndex.E (PrimeCyclic p) (2*m)).isClosedEmbedding_realization_coe
    (Set.toFinite _)).isEmbedding.secondCountableTopology

omit [NeZero p] in theorem primeDomain_conn (m : ℕ) : IsConnBelow (2*m) (PrimeDomain p m) :=
  GIndex.isConnBelow_E _ _

/-- Each cyclic join factor has covering dimension at most 2m. -/
theorem primeDomain_dim (m : ℕ) : HasCoveringDimLE (PrimeDomain p m) (2*m) :=
  hasCoveringDimLE_realization _ (GIndex.dimension_E_le _ _)

theorem primeProduct_dim (k : ℕ) (m : Fin k → ℕ) :
    HasCoveringDimLE (∀ i, PrimeDomain p (m i)) (∑ i, 2*m i) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact hasCoveringDimLE_zero_of_subsingleton _
  | succ k ih =>
    let e : (∀ i : Fin (k + 1), PrimeDomain p (m i)) ≃ₜ
      PrimeDomain p (m 0) × (∀ i : Fin k, PrimeDomain p (m i.succ)) :=
      { toEquiv :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun z => Fin.cons z.1 z.2
          left_inv := fun x => Fin.cons_self_tail x
          right_inv := fun _ => rfl }
        continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i =>
          Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i }
    rw [Fin.sum_univ_succ]
    exact e.isEmbedding.hasCoveringDimLE
      (hasCoveringDimLE_prod (primeDomain_dim _) (ih fun i => m i.succ))

instance primeProduct_actionContinuous {k : ℕ} (m : Fin k → ℕ) :
    ContinuousConstSMul (PrimeGroup p k) (∀ i, PrimeDomain p (m i)) where
  continuous_const_smul g := continuous_pi fun i =>
    (continuous_const_smul (g i)).comp (continuous_apply i)

private def primeFaceProduct {C : Type} [Fintype C] {N : ℕ}
    (σ : C → Finset (Fin (N + 1))) : Set (C → Fin (N + 1) → ℝ) :=
  Set.pi Set.univ fun c => face (σ c)

private theorem primeDP_eq_union_faces {C : Type} [Fintype C] (N : ℕ) :
    DeletedProduct.DP (Fin (N + 1)) C =
      ⋃ σ : {σ : C → Finset (Fin (N + 1)) // ∀ c c', c ≠ c' → Disjoint (σ c) (σ c')},
        primeFaceProduct σ.1 := by
  classical
  ext x
  simp only [Set.mem_iUnion, primeFaceProduct, Set.mem_pi, Set.mem_univ, true_implies]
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

private theorem primeDP_isENR {C : Type} [Fintype C] (N : ℕ) :
    IsENR (DeletedProduct.DP (Fin (N + 1)) C) := by
  rw [primeDP_eq_union_faces]
  exact isENR_iUnion_of_convex (fun σ => isClosed_set_pi fun c _ => isClosed_face (σ.1 c))
    (fun σ => convex_pi fun c _ => PLApprox.convex_face (σ.1 c))

private theorem primeDP_compact {C : Type} [Fintype C] (N : ℕ) :
    IsCompact (DeletedProduct.DP (Fin (N + 1)) C) := by
  rw [primeDP_eq_union_faces]
  exact isCompact_iUnion fun σ => isCompact_univ_pi fun c => isCompact_face (σ.1 c)

/-- A product of the cyclic join factors maps equivariantly to the deleted product of
the indicated simplex. No primality assumption is needed for this configuration-space step. -/
theorem exists_prime_block_configuration {k N : ℕ} (m : Fin k → ℕ)
    (hN : N + 1 = (∑ i, 2*m i) + p ^ k) :
    ∃ F : C((∀ i, PrimeDomain p (m i)), DeletedProduct.DP (Fin (N + 1)) (PrimeGroup p k)),
      ∀ (g : PrimeGroup p k) x, F (g • x) = g • F x := by
  let _ : CompactSpace (DeletedProduct.DP (Fin (N + 1)) (PrimeGroup p k)) :=
    isCompact_iff_compactSpace.mp (primeDP_compact _)
  have hdim := primeProduct_dim (p := p) k m
  have hcard : Fintype.card (PrimeGroup p k) = p ^ k := by simp [PrimeGroup, PrimeCyclic, ZMod.card]
  have hle : Fintype.card (PrimeGroup p k) ≤ Fintype.card (Fin (N + 1)) := by
    rw [hcard, Fintype.card_fin, hN]; omega
  have hconn : IsConnBelow (∑ i, 2*m i) (DeletedProduct.DP (Fin (N + 1)) (PrimeGroup p k)) := by
    apply DeletedProduct.connGE_DP hle
    rw [Fintype.card_fin, hcard, hN]
    push_cast
    omega
  have hfree : ∀ x : (∀ i, PrimeDomain p (m i)), stabilizer (PrimeGroup p k) x = ⊥ := by
    intro x
    ext g
    simp only [mem_stabilizer_iff, Subgroup.mem_bot]
    constructor
    · intro h
      funext i
      have hi : g i • x i = x i := congrFun h i
      exact GIndex.isFreeAction_E _ _ hi
    · rintro rfl
      exact one_smul _ _
  obtain ⟨F, hF, _⟩ :=
    EquivHopf.exists_equivariant_extension_of_free (G := PrimeGroup p k)
      (A := (∅ : Set (∀ i, PrimeDomain p (m i)))) isClosed_empty (fun _ _ h => h.elim)
      hdim (fun x _ => hfree x) (primeDP_isENR N) hconn
      ⟨fun x => x.2.elim, continuous_of_discreteTopology⟩ (fun _ x => x.2.elim)
  exact ⟨F, hF⟩



section Grouped

variable {k ell d : ℕ} {r n : Fin k → ℕ} {m : Fin ell → ℕ}
  (e : (Σ j : Fin k, Fin (r j)) ≃ Fin ell)

/-- The cohomological step needed for the prime grouped criterion. It is stated here
as a separate hypothesis, to separate the configuration-space construction from the Euler
obstruction. The representation is d copies of the real reduced regular representation. -/
def PrimeGridZeros (p : ℕ) [NeZero p] {ell : ℕ} (m : Fin ell → ℕ) (d : ℕ) : Prop :=
  ∀ F : (∀ i, PrimeDomain p (m i)) → Fin d → PrimeGroup p ell → ℝ,
    Continuous F →
    (∀ x l, ∑ b, F x l b = 0) →
    (∀ (g : PrimeGroup p ell) x l b, F (g • x) l b = F x l (g⁻¹*b)) →
    ∃ x, F x = 0

private abbrev PrimeConfig (j : Fin k) :=
  C((∀ t : Fin (r j), PrimeDomain p (m (e ⟨j,t⟩))),
    DeletedProduct.DP (Fin (n j + 1)) (PrimeGroup p (r j)))

private def restrictPrimeDomain (x : ∀ i, PrimeDomain p (m i)) (j : Fin k) :
    ∀ t : Fin (r j), PrimeDomain p (m (e ⟨j,t⟩)) := fun t => x (e ⟨j,t⟩)

private def restrictPrimeLabel (b : PrimeGroup p ell) (j : Fin k) :
    PrimeGroup p (r j) := fun t => b (e ⟨j,t⟩)

private def primeGridPoint (F : ∀ j, PrimeConfig (p := p) (m := m) (n := n) e j)
    (x : ∀ i, PrimeDomain p (m i)) (b : PrimeGroup p ell) : Ambient n :=
  fun j => (F j (restrictPrimeDomain e x j)).1 (restrictPrimeLabel e b j)

omit [NeZero p] in
private theorem primeGridPoint_mem (F : ∀ j, PrimeConfig (p := p) (m := m) (n := n) e j)
    (x : ∀ i, PrimeDomain p (m i)) (b : PrimeGroup p ell) :
    primeGridPoint e F x b ∈ simplexProduct n :=
  fun j => (F j (restrictPrimeDomain e x j)).2.1 _

omit [NeZero p] in
private theorem continuous_primeGridPoint (F : ∀ j, PrimeConfig (p := p) (m := m) (n := n) e j)
    (b : PrimeGroup p ell) :
    Continuous (fun x => primeGridPoint e F x b) :=
  continuous_pi fun j =>
    (continuous_apply _).comp (continuous_subtype_val.comp
      ((F j).continuous.comp (continuous_pi fun t => continuous_apply (e ⟨j,t⟩))))

omit [NeZero p] in
private theorem primeGridPoint_smul (F : ∀ j, PrimeConfig (p := p) (m := m) (n := n) e j)
    (hF : ∀ j (g : PrimeGroup p (r j))
      (x : ∀ t : Fin (r j), PrimeDomain p (m (e ⟨j,t⟩))),
      F j (g • x) = g • F j x)
    (g : PrimeGroup p ell) (x : ∀ i, PrimeDomain p (m i)) (b : PrimeGroup p ell) :
    primeGridPoint e F (g • x) b = primeGridPoint e F x (g⁻¹*b) := by
  funext j
  have hg : restrictPrimeDomain e (g • x) j =
      restrictPrimeLabel e g j • restrictPrimeDomain e x j := rfl
  unfold primeGridPoint
  rw [hg, hF j]
  rfl

private def primeTestMap (F : ∀ j, PrimeConfig (p := p) (m := m) (n := n) e j)
    (f : Ambient n → Fin d → ℝ)
    (x : ∀ i, PrimeDomain p (m i)) (l : Fin d) (b : PrimeGroup p ell) : ℝ :=
  f (primeGridPoint e F x b) l -
    (p ^ ell : ℝ)⁻¹ * ∑ c, f (primeGridPoint e F x c) l

/-- The prime grouped rectangular coincidence theorem conditional on the explicit
regular-representation zero theorem. The configuration map is established without
assuming any cohomological obstruction beyond this named hypothesis. -/
theorem exists_points_grouped_prime_of_zeros
    (hz : PrimeGridZeros p m d)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), 2*m (e ⟨j,t⟩)) + p ^ r j)
    (f : Ambient n → Fin d → ℝ) (hf : ContinuousOn f (simplexProduct n)) :
    HasPoints (A := fun j => PrimeGroup p (r j)) f := by
  choose F hF using fun j => exists_prime_block_configuration
    (fun t : Fin (r j) => m (e ⟨j,t⟩)) (hn j)
  have hc (b : PrimeGroup p ell) (l : Fin d) :
      Continuous fun x : (∀ i, PrimeDomain p (m i)) => f (primeGridPoint e F x b) l :=
    (continuous_apply l).comp
      (hf.comp_continuous (continuous_primeGridPoint e F b)
        (fun x => primeGridPoint_mem e F x b))
  have hcont : Continuous (primeTestMap e F f) :=
    continuous_pi fun l => continuous_pi fun b =>
      (hc b l).sub (continuous_const.mul (continuous_finsetSum _ fun c _ => hc c l))
  have hsum (x : ∀ i, PrimeDomain p (m i)) (l : Fin d) :
      ∑ b, primeTestMap e F f x l b = 0 := by
    have hcard : (Fintype.card (PrimeGroup p ell) : ℝ) = p ^ ell := by
      simp [PrimeGroup, PrimeCyclic, ZMod.card]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
    simp only [primeTestMap, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
    field_simp
    ring
  have heq (g : PrimeGroup p ell) (x : ∀ i, PrimeDomain p (m i)) (l : Fin d)
      (b : PrimeGroup p ell) :
      primeTestMap e F f (g • x) l b = primeTestMap e F f x l (g⁻¹*b) := by
    simp only [primeTestMap, primeGridPoint_smul e F hF]
    congr 2
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ => rfl
  obtain ⟨x, hx⟩ := hz (primeTestMap e F f) hcont hsum heq
  refine ⟨fun j a => (F j (restrictPrimeDomain e x j)).1 a,
    fun j a => (F j (restrictPrimeDomain e x j)).2.1 a, ?_,
    fun l => (p ^ ell : ℝ)⁻¹ * ∑ c, f (primeGridPoint e F x c) l, ?_⟩
  · intro j a b hab
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact ((F j (restrictPrimeDomain e x j)).2.2 a b hab v).elim (mem_supp.1 hv) (mem_supp.1 hv')
  · intro a
    let b : PrimeGroup p ell := fun i => a (e.symm i).1 (e.symm i).2
    have hb : ∀ j, restrictPrimeLabel e b j = a j := by
      intro j
      funext t
      change a (e.symm (e ⟨j,t⟩)).1 (e.symm (e ⟨j,t⟩)).2 = a j t
      exact congrArg (fun q : Σ j : Fin k, Fin (r j) => a q.1 q.2) (e.symm_apply_apply ⟨j,t⟩)
    funext l
    have hzero := sub_eq_zero.mp (congrFun (congrFun hx l) b)
    change f (primeGridPoint e F x b) l =
      (p ^ ell : ℝ)⁻¹ * ∑ c, f (primeGridPoint e F x c) l at hzero
    have hgrid : primeGridPoint e F x b = fun j => (F j (restrictPrimeDomain e x j)).1 (a j) := by
      funext j
      unfold primeGridPoint
      rw [hb]
    rw [hgrid] at hzero
    exact hzero

/-- The corresponding rectangular face-family statement, with the same explicit
zero theorem as a hypothesis. -/
theorem admissible_grouped_prime_of_zeros
    (hz : PrimeGridZeros p m d)
    (hn : ∀ j, n j + 1 = (∑ t : Fin (r j), 2*m (e ⟨j,t⟩)) + p ^ r j) :
    Admissible (fun j => PrimeGroup p (r j)) d n :=
  fun f hf => (exists_points_grouped_prime_of_zeros e hz hn f hf).hasFamily

end Grouped

end TopComb.SimonProductTverberg
