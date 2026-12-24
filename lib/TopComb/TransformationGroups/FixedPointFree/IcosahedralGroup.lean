module

public import TopComb.TransformationGroups.FixedPointFree.DiskActions
public import TopComb.TransformationGroups.FixedPointFree.PentagonComplex
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

/-!
# Actions of the icosahedral group on disks

The alternating group on five letters, which is the group of the rotations of the icosahedron, acts
on closed disks without a common fixed point, and with a fixed point set of the homotopy type of any
finite simplicial complex: see G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), Theorem I.8.1 (p. 58).

For a finite simplicial complex `K` we take the join of `K`, of the five letters, and of the acyclic
complex of the six pentagons (`TopComb.pentagonComplex`). The realization of the join is simply
connected and acyclic, hence contractible (`TopComb.contractibleSpace_join`). The group acts
trivially on `K`, and no face of the other two complexes is invariant, so the fixed point set of the
join is `K`. The result follows by `TopComb.exists_mulAction_closedBall`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp Set Metric TopologicalSpace
open scoped ContinuousMap

namespace TopComb

/-! ### Joins with an acyclic complex -/

section Join

variable {α β : Type} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

/-- **Joins with an acyclic complex are contractible**: let `K` be a nonempty finite simplicial
complex and let `L` be a finite simplicial complex with path-connected realization whose augmented
integral chain complex is exact. Then the realization of the join `K ∗ L` is contractible. -/
theorem contractibleSpace_join [Finite α] [Nonempty α] [Finite β] [LinearOrder β]
    (hL : IsConnBelow 1 L.Realization) (h : ∀ n, Limits.IsZero ((augChains L).homology n)) :
    ContractibleSpace (K.join L).Realization := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let : LinearOrder α := LinearOrder.lift' e e.injective
  have hs : SimplyConnectedSpace (K.join L).Realization :=
    (isConnBelow_two_join_of_right hL).simplyConnectedSpace
  have hc (n : ℕ) : IsConnBelow (n + 2) (K.join L).Realization := by
    refine isConnBelow_add_two_of_homology fun j hj _ => ?_
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have h1 := isZero_homology_tensorObj_succ (C := augChains K) (D := augChains L) (a := 0)
      (b := m + 1) (fun i hi => by
        obtain rfl := Nat.le_zero.1 hi
        exact isZero_augChains_homology_zero) (fun j _ => h j) (m := m + 1) (by omega)
    exact (h1.of_iso ((HomologicalComplex.homologyFunctor _ _ (m + 2)).mapIso
      (augChainsJoinIso K L))).of_iso
        (@augChainsHomologyIso (α ⊕ β) (K.join L) (sumLexOrder α β) m).symm
  let _ := sumLexOrder α β
  let _ := (K.join L).realizationCWComplex
  obtain ⟨x⟩ := (hc 0).1
  exact TauCeti.contractibleSpace_of_subsingleton_homotopyGroup x fun n =>
    (hc n).2 x (n + 1) (by omega)

/-- The join of invariant complexes is invariant. -/
theorem map_sumCongr_mem_join {e : Equiv.Perm α} {f : Equiv.Perm β}
    (he : ∀ s, s.map e.toEmbedding ∈ K ↔ s ∈ K) (hf : ∀ s, s.map f.toEmbedding ∈ L ↔ s ∈ L)
    (s : Finset (α ⊕ β)) :
    s.map (Equiv.Perm.sumCongr e f).toEmbedding ∈ K.join L ↔ s ∈ K.join L := by
  have h1 : (s.map (Equiv.Perm.sumCongr e f).toEmbedding).toLeft = s.toLeft.map e.toEmbedding := by
    ext a
    simp
  have h2 : (s.map (Equiv.Perm.sumCongr e f).toEmbedding).toRight =
      s.toRight.map f.toEmbedding := by
    ext a
    simp
  rw [AbstractSimplicialComplex.mem_join_iff, AbstractSimplicialComplex.mem_join_iff, h1, h2,
    he, hf, Finset.map_eq_empty, Finset.map_eq_empty, Finset.map_nonempty]

theorem mem_bot_complex_iff {s : Finset α} :
    s ∈ (⊥ : AbstractSimplicialComplex α) ↔ ∃ v, s = {v} := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩

theorem map_mem_bot_complex (e : Equiv.Perm α) (s : Finset α) :
    s.map e.toEmbedding ∈ (⊥ : AbstractSimplicialComplex α) ↔
      s ∈ (⊥ : AbstractSimplicialComplex α) := by
  rw [mem_bot_complex_iff, mem_bot_complex_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨e.symm v, Finset.map_injective e.toEmbedding (hv.trans ?_)⟩
    simp
  · rintro ⟨v, rfl⟩
    exact ⟨e v, Finset.map_singleton _ _⟩

end Join

/-! ### The action on the pentagons -/

theorem pentagon_unique : ∀ c d : Fin 6,
    (∀ i j, i ≠ j → (PentagonAdj c i j ↔ PentagonAdj d i j)) → c = d := by decide +kernel

/-- An even permutation of the letters permutes the six pentagons; an odd permutation takes them to
the complementary pentagons. -/
theorem exists_pentagon_perm (σ : Equiv.Perm (Fin 5)) : ∀ c, ∃ d, ∀ i j, i ≠ j →
    (PentagonAdj d (σ i) (σ j) ↔ (PentagonAdj c i j ↔ Equiv.Perm.sign σ = 1)) := by
  have hswap : ∀ x y : Fin 5, x ≠ y → ∀ c, ∃ d, ∀ i j, i ≠ j →
      (PentagonAdj d (Equiv.swap x y i) (Equiv.swap x y j) ↔ ¬ PentagonAdj c i j) := by
    decide +kernel
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact fun c => ⟨c, fun i j _ => by simp⟩
  | swap_mul f x y hxy ih =>
    intro c
    obtain ⟨d, hd⟩ := ih c
    obtain ⟨e, he⟩ := hswap x y hxy d
    refine ⟨e, fun i j hij => ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he _ _ (f.injective.ne hij), hd i j hij,
      map_mul, Equiv.Perm.sign_swap hxy]
    rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h <;> simp [h]

/-- The image of a pentagon under an even permutation of the letters. -/
def pentagonImage (σ : alternatingGroup (Fin 5)) (c : Fin 6) : Fin 6 :=
  (exists_pentagon_perm σ.1 c).choose

theorem pentagonAdj_image (σ : alternatingGroup (Fin 5)) (c : Fin 6) {i j : Fin 5} (h : i ≠ j) :
    PentagonAdj (pentagonImage σ c) (σ.1 i) (σ.1 j) ↔ PentagonAdj c i j := by
  exact ((exists_pentagon_perm σ.1 c).choose_spec i j h).trans
    (iff_true_right (Equiv.Perm.mem_alternatingGroup.1 σ.2))

/-- The action of the alternating group on the six pentagons. -/
@[instance_reducible]
def pentagonAction : MulAction (alternatingGroup (Fin 5)) (Fin 6) where
  smul := pentagonImage
  one_smul c := pentagon_unique _ _ fun _ _ h => pentagonAdj_image 1 c h
  mul_smul σ τ c := pentagon_unique _ _ fun i j h => by
    change PentagonAdj (pentagonImage (σ * τ) c) i j ↔
      PentagonAdj (pentagonImage σ (pentagonImage τ c)) i j
    have h1 : (σ * τ)⁻¹.1 i ≠ (σ * τ)⁻¹.1 j := (Equiv.injective _).ne h
    have h2 : τ.1 ((σ * τ)⁻¹.1 i) ≠ τ.1 ((σ * τ)⁻¹.1 j) := τ.1.injective.ne h1
    have h3 (k : Fin 5) : σ.1 (τ.1 ((σ * τ)⁻¹.1 k)) = k := by simp
    have h4 := (pentagonAdj_image (σ * τ) c h1).trans
      ((pentagonAdj_image τ c h1).symm.trans (pentagonAdj_image σ _ h2).symm)
    rw [h3, h3] at h4
    have h5 (k : Fin 5) : (σ * τ).1 ((σ * τ)⁻¹.1 k) = k := by simp
    rwa [h5, h5] at h4

/-- No pentagon is invariant under the alternating group. -/
theorem exists_pentagonImage_ne (c : Fin 6) : ∃ σ, pentagonImage σ c ≠ c := by
  have h : ∀ c, ∃ x y z : Fin 5, x ≠ y ∧ y ≠ z ∧ ∃ i j, i ≠ j ∧ PentagonAdj c i j ∧
      ¬ PentagonAdj c ((Equiv.swap x y * Equiv.swap y z) i)
        ((Equiv.swap x y * Equiv.swap y z) j) := by decide +kernel
  obtain ⟨x, y, z, hxy, hyz, i, j, hij, h1, h2⟩ := h c
  refine ⟨⟨Equiv.swap x y * Equiv.swap y z, ?_⟩, fun hc => h2 ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap hyz]
    rfl
  · have h3 := (pentagonAdj_image ⟨Equiv.swap x y * Equiv.swap y z, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hxy,
        Equiv.Perm.sign_swap hyz]
      rfl⟩ c hij).2 h1
    rwa [hc] at h3

/-- The action on the pentagons as a homomorphism. -/
def pentagonHom : alternatingGroup (Fin 5) →* Equiv.Perm (Fin 6) :=
  @MulAction.toPermHom _ _ _ pentagonAction

theorem pentagonHom_apply (σ : alternatingGroup (Fin 5)) (c : Fin 6) :
    pentagonHom σ c = pentagonImage σ c := rfl

/-- The complex of the pentagons is invariant. -/
theorem map_mem_pentagonComplex (σ : alternatingGroup (Fin 5)) (s : Finset (Fin 5 ⊕ Fin 6)) :
    s.map (Equiv.Perm.sumCongr σ.1 (pentagonHom σ)).toEmbedding ∈ pentagonComplex ↔
      s ∈ pentagonComplex := by
  have hl (i : Fin 5) : .inl (σ.1 i) ∈ s.map (Equiv.Perm.sumCongr σ.1 (pentagonHom σ)).toEmbedding ↔
      .inl i ∈ s := by simp
  have hr (c : Fin 6) : .inr (pentagonHom σ c) ∈
      s.map (Equiv.Perm.sumCongr σ.1 (pentagonHom σ)).toEmbedding ↔ .inr c ∈ s := by simp
  rw [mem_pentagonComplex, mem_pentagonComplex, Finset.map_nonempty]
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · rw [← σ.1.forall_congr_right]
    refine forall_congr' fun i => ?_
    rw [← σ.1.forall_congr_right]
    refine forall_congr' fun j => ?_
    rw [← σ.1.forall_congr_right]
    refine forall_congr' fun k => ?_
    rw [hl, hl, hl, σ.1.injective.eq_iff, σ.1.injective.eq_iff, σ.1.injective.eq_iff]
  · rw [← (pentagonHom σ).forall_congr_right]
    refine forall_congr' fun c => ?_
    rw [← (pentagonHom σ).forall_congr_right]
    refine forall_congr' fun d => ?_
    rw [hr, hr, (pentagonHom σ).injective.eq_iff]
  · rw [← (pentagonHom σ).forall_congr_right]
    refine forall_congr' fun c => ?_
    rw [← σ.1.forall_congr_right]
    refine forall_congr' fun i => ?_
    rw [← σ.1.forall_congr_right]
    refine forall_congr' fun j => ?_
    rw [hl, hl, hr, σ.1.injective.eq_iff]
    refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [pentagonHom_apply, pentagonAdj_image σ c hij]

/-! ### The join -/

section Main

variable {ι : Type} [Fintype ι] (K : AbstractSimplicialComplex ι)

/-- The join of `K`, of the five letters and of the complex of the pentagons. -/
def icosahedralJoin : AbstractSimplicialComplex ((ι ⊕ Fin 5) ⊕ (Fin 5 ⊕ Fin 6)) :=
  (K.join ⊥).join pentagonComplex

variable (ι) in
/-- The action of the alternating group on the vertices of the join, trivial on the vertices of
`K`. -/
def icosahedralHom :
    alternatingGroup (Fin 5) →* Equiv.Perm ((ι ⊕ Fin 5) ⊕ (Fin 5 ⊕ Fin 6)) :=
  (Equiv.Perm.sumCongrHom _ _).comp
    (((Equiv.Perm.sumCongrHom _ _).comp (MonoidHom.prod 1 (Subgroup.subtype _))).prod
      ((Equiv.Perm.sumCongrHom _ _).comp ((Subgroup.subtype _).prod pentagonHom)))

variable {K}

omit [Fintype ι] in
theorem map_mem_icosahedralJoin (σ : alternatingGroup (Fin 5)) (s) :
    s.map (icosahedralHom ι σ).toEmbedding ∈ icosahedralJoin K ↔ s ∈ icosahedralJoin K :=
  map_sumCongr_mem_join (map_sumCongr_mem_join (fun s => by
    change s.map (Function.Embedding.refl ι) ∈ K ↔ _
    rw [Finset.map_refl])
    (map_mem_bot_complex σ.1)) (map_mem_pentagonComplex σ) s

omit [Fintype ι] in
theorem mem_icosahedralJoin {s : Finset ((ι ⊕ Fin 5) ⊕ (Fin 5 ⊕ Fin 6))}
    (hs : s ∈ icosahedralJoin K) :
    (∀ i j, .inl (.inr i) ∈ s → .inl (.inr j) ∈ s → i = j) ∧
    (∀ i j k, .inr (.inl i) ∈ s → .inr (.inl j) ∈ s → .inr (.inl k) ∈ s →
      i = j ∨ j = k ∨ i = k) ∧ ∀ c d, .inr (.inr c) ∈ s → .inr (.inr d) ∈ s → c = d := by
  obtain ⟨-, h1, h2⟩ := AbstractSimplicialComplex.mem_join_iff.1 hs
  refine ⟨fun i j hi hj => ?_, fun i j k hi hj hk => ?_, fun c d hc hd => ?_⟩
  · rw [← Finset.mem_toLeft] at hi hj
    obtain ⟨-, -, h3⟩ := AbstractSimplicialComplex.mem_join_iff.1
      (h1.resolve_left (Finset.ne_empty_of_mem hi))
    rw [← Finset.mem_toRight] at hi hj
    obtain ⟨v, hv⟩ := mem_bot_complex_iff.1 (h3.resolve_left (Finset.ne_empty_of_mem hi))
    rw [hv, Finset.mem_singleton] at hi hj
    exact hi.trans hj.symm
  · rw [← Finset.mem_toRight] at hi hj hk
    exact (h2.resolve_left (Finset.ne_empty_of_mem hi)).2.1 i j k hi hj hk
  · rw [← Finset.mem_toRight] at hc hd
    exact (h2.resolve_left (Finset.ne_empty_of_mem hc)).2.2.1 c d hc hd

/-- The fixed points of the join are the points of `K`. -/
def fixedPolyhedronHomeomorph {R : (ι ⊕ Fin 5) ⊕ (Fin 5 ⊕ Fin 6) → _ → Prop}
    (hR : ∀ v w, R v w ↔ ∃ σ, icosahedralHom ι σ v = w) :
    polyhedronRel (icosahedralJoin K).toPreAbstractSimplicialComplex R ≃ₜ
      polyhedronRel K.toPreAbstractSimplicialComplex fun _ _ => False :=
  have h0 (x : polyhedronRel (icosahedralJoin K).toPreAbstractSimplicialComplex R) :
      (∀ i, x.1 (.inl (.inr i)) = 0) ∧ ∀ v, x.1 (.inr v) = 0 := by
    obtain ⟨h1, h2, h3⟩ := mem_icosahedralJoin x.2.1.2.2
    have hx (σ) (v) : x.1 (icosahedralHom ι σ v) = x.1 v :=
      (x.2.2 _ _ ((hR _ _).2 ⟨σ, rfl⟩)).symm
    have hpos {v} (hv : x.1 v ≠ 0) (σ) :
        icosahedralHom ι σ v ∈ superlevel x.1 0 :=
      mem_superlevel.2 (hx σ v ▸ lt_of_le_of_ne (x.2.1.1 v) hv.symm)
    have htr (i j : Fin 5) : ∃ σ : alternatingGroup (Fin 5), σ.1 i = j := by
      have := alternatingGroup.isPretransitive_of_three_le_card (Fin 5) (by simp)
      exact MulAction.exists_smul_eq (alternatingGroup (Fin 5)) i j
    refine ⟨fun i => ?_, Sum.rec (fun i => ?_) fun c => ?_⟩
    · by_contra h
      obtain ⟨σ, hσ⟩ := htr i 0
      obtain ⟨τ, hτ⟩ := htr i 1
      have h4 : σ.1 i = τ.1 i := h1 _ _ (hpos h σ) (hpos h τ)
      rw [hσ, hτ] at h4
      exact absurd h4 (by decide)
    · by_contra h
      obtain ⟨σ, hσ⟩ := htr i 0
      obtain ⟨τ, hτ⟩ := htr i 1
      obtain ⟨υ, hυ⟩ := htr i 2
      have h4 : σ.1 i = τ.1 i ∨ τ.1 i = υ.1 i ∨ σ.1 i = υ.1 i :=
        h2 _ _ _ (hpos h σ) (hpos h τ) (hpos h υ)
      rw [hσ, hτ, hυ] at h4
      exact absurd h4 (by decide)
    · by_contra h
      obtain ⟨σ, hσ⟩ := exists_pentagonImage_ne c
      refine hσ (h3 _ _ (hpos h σ) ?_)
      have := hpos h 1
      rwa [map_one] at this
  { toFun := fun x => ⟨fun a => x.1 (.inl (.inl a)), by
      refine ⟨⟨fun a => x.2.1.1 _, ?_, ?_⟩, fun _ _ h => h.elim⟩
      · have h1 := x.2.1.2.1
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
        simpa [(h0 x).1, (h0 x).2] using h1
      · obtain ⟨v, hv⟩ := (AbstractSimplicialComplex.mem_join_iff.1 x.2.1.2.2).1
        have hv' := (mem_superlevel.1 hv).ne'
        rcases v with (a | i) | v
        · have h1 : (superlevel x.1 0).toLeft.toLeft =
              superlevel (fun a => x.1 (.inl (.inl a))) 0 := by
            ext b
            simp [mem_superlevel]
          have ha : a ∈ (superlevel x.1 0).toLeft.toLeft := by simpa using hv
          have h2 := (AbstractSimplicialComplex.mem_join_iff.1 x.2.1.2.2).2.1.resolve_left
            fun h => by simp [h] at ha
          have h3 := (AbstractSimplicialComplex.mem_join_iff.1 h2).2.1.resolve_left
            fun h => by simp [h] at ha
          rwa [h1] at h3
        · exact absurd ((h0 x).1 i) hv'
        · exact absurd ((h0 x).2 v) hv'⟩
    invFun := fun y => ⟨Sum.elim (Sum.elim y.1 0) 0, by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rintro ((a | i) | v)
        exacts [y.2.1.1 a, le_rfl, le_rfl]
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simpa using y.2.1.2.1
      · let s := superlevel (Sum.elim (Sum.elim y.1 0) 0 : (ι ⊕ Fin 5) ⊕ (Fin 5 ⊕ Fin 6) → ℝ) 0
        have h1 : s.toLeft.toLeft = superlevel y.1 0 := by
          ext b
          simp [s, mem_superlevel]
        have h2 : s.toLeft.toRight = ∅ := by
          ext b
          simp [s, mem_superlevel]
        have h3 : s.toRight = ∅ := by
          ext b
          simp [s, mem_superlevel]
        have h4 : superlevel y.1 0 ∈ K := y.2.1.2.2
        obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces h4).1
        have ha' : a ∈ s.toLeft.toLeft := h1 ▸ ha
        refine AbstractSimplicialComplex.mem_join_iff.2 ⟨⟨.inl (.inl a), by simpa using ha'⟩,
          .inr (AbstractSimplicialComplex.mem_join_iff.2 ⟨⟨.inl a, by simpa using ha'⟩,
            .inr (h1 ▸ h4), .inl h2⟩), .inl h3⟩
      · intro v w hvw
        obtain ⟨σ, rfl⟩ := (hR v w).1 hvw
        rcases v with (a | i) | i | c <;> rfl⟩
    left_inv := fun x => Subtype.ext (funext fun v => by
      rcases v with (a | i) | v
      exacts [rfl, ((h0 x).1 i).symm, ((h0 x).2 v).symm])
    right_inv := fun _ => rfl
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
      exact (continuous_apply (Sum.inl (Sum.inl a))).comp continuous_subtype_val
    continuous_invFun := by
      refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
      rcases v with (a | i) | v
      · exact (continuous_apply a).comp continuous_subtype_val
      · exact continuous_const
      · exact continuous_const }

variable (K)

/-- **Actions of the icosahedral group on disks** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem I.8.1, p. 58): for every finite simplicial complex `K` and every sufficiently large
`n` there is an action of the alternating group on five letters on the closed disk `Dⁿ` whose fixed
point set has the homotopy type of `K`. The complex `K` may be empty. -/
theorem exists_mulAction_alternatingGroup_closedBall {n : ℕ} (hn : 2 * Fintype.card ι + 32 < n) :
    ∃ _ : MulAction (alternatingGroup (Fin 5)) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ContinuousConstSMul (alternatingGroup (Fin 5))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        Nonempty (MulAction.fixedPoints (alternatingGroup (Fin 5))
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₕ K.Realization) := by
  let V := (ι ⊕ Fin 5) ⊕ (Fin 5 ⊕ Fin 6)
  let _ : MulAction (alternatingGroup (Fin 5)) V := MulAction.compHom V (icosahedralHom ι)
  have hu : Finset.univ ∉ (icosahedralJoin K).toPreAbstractSimplicialComplex := fun h =>
    absurd ((mem_icosahedralJoin h).1 0 1 (Finset.mem_univ _) (Finset.mem_univ _)) (by decide)
  have : ContractibleSpace (openModel (icosahedralJoin K).toPreAbstractSimplicialComplex) := by
    let _ := sumLexOrder (Fin 5) (Fin 6)
    have h1 : ContractibleSpace (icosahedralJoin K).Realization :=
      contractibleSpace_join isConnBelow_one_pentagonComplex isZero_pentagonComplex_homology
    obtain ⟨e⟩ := nonempty_homotopyEquiv_openModel (icosahedralJoin K)
    exact e.contractibleSpace
  obtain ⟨act, hact, ⟨e⟩⟩ := exists_mulAction_closedBall (G := alternatingGroup (Fin 5))
    (K := (icosahedralJoin K).toPreAbstractSimplicialComplex)
    (fun σ s => map_mem_icosahedralJoin σ s) hu (n := n) (by simp; omega)
  obtain ⟨e₂⟩ := nonempty_openModelRel_homotopyEquiv
    (icosahedralJoin K).toPreAbstractSimplicialComplex (sameOrbit (alternatingGroup (Fin 5)))
  exact ⟨act, hact, ⟨(e.trans e₂).trans ((fixedPolyhedronHomeomorph fun _ _ => Iff.rfl).trans
    (realizationHomeomorphPolyhedron K).symm).toHomotopyEquiv⟩⟩

/-- **Actions of the icosahedral group on disks without fixed points** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem I.8.1, p. 58): the alternating group on five letters acts
on the closed disk `Dⁿ`, for every `n > 32`, without a common fixed point. -/
theorem exists_mulAction_alternatingGroup_closedBall_fixedPointFree {n : ℕ} (hn : 32 < n) :
    ∃ _ : MulAction (alternatingGroup (Fin 5)) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ContinuousConstSMul (alternatingGroup (Fin 5))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        MulAction.fixedPoints (alternatingGroup (Fin 5))
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = ∅ := by
  obtain ⟨act, hact, ⟨e⟩⟩ := exists_mulAction_alternatingGroup_closedBall
    (⊤ : AbstractSimplicialComplex Empty) (n := n) (by simpa using hn)
  refine ⟨act, hact, eq_empty_of_forall_notMem fun x hx => ?_⟩
  obtain ⟨v, -⟩ := ((⊤ : AbstractSimplicialComplex Empty).isRelLowerSet_faces
    (AbstractSimplicialComplex.support_mem _ (e ⟨x, hx⟩))).1
  exact v.elim

end Main

end TopComb
