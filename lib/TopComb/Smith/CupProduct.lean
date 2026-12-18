module

public import TopComb.Smith.Cochains
public import TopComb.Smith.CohomologyRank

@[expose] public section

/-!
# Cup products of simplicial cochains

Products in the cohomology of a simplicial pair, for the ordered chains `C(K, L)` of
`TopComb.Smith` (a linear order on the vertices). Bredon, *Introduction to Compact Transformation
Groups*, uses the cup product in Čech cohomology in Section III.10 (p. 162 and Lemma III.10.8,
p. 163); this file gives the simplicial products on the nerves.

**Pairings of cochain complexes.** A family of bilinear maps
`Hom(A_p, M) × Hom(B_q, N) → Hom(E_n, P)`, `p + q = n`, satisfying the Leibniz rule
`(φ ∪ ψ) ∘ ∂ = (φ ∘ ∂) ∪ ψ + (−1)ᵖ φ ∪ (ψ ∘ ∂)` (`Smith.CochainPairing`) descends to a bilinear
map on cohomology (`Smith.CochainPairing.homologyPairing`), computed on classes of cocycles by
`Smith.CochainPairing.homologyPairing_homologyπ`.

**The Alexander–Whitney product.** For subcomplexes `L₁, L₂, L₃` of `K` with every face of `K`
in `L₃` lying in `L₁` or in `L₂`, and an `R`-bilinear pairing `μ : M₁ × M₂ → M₃`, cochains
`φ ∈ Hom(Cᵖ(K, L₁), M₁)` and `ψ ∈ Hom(C^q(K, L₂), M₂)` have the product
`(φ ∪ ψ)[v₀, …, v_{p+q}] = μ(φ[v₀, …, v_p], ψ[v_p, …, v_{p+q}])` on the cells
`v₀ < ⋯ < v_{p+q}` (`Smith.cupCochain`). The value of a cochain on an arbitrary vertex tuple is
its value on the chain of the tuple (`Smith.tupleEval`, through TauCeti's
`OrderedSimplicialChain.tupleChain`), and the product is evaluated on vertex sequences
(`Smith.seqCup`); the Leibniz rule is an identity of vertex sequences (`Smith.seqCup_leibniz`).

* `Smith.cupHom μ h hL`: the product `Hᵖ(K, L₁; M₁) × H^q(K, L₂; M₂) → Hⁿ(K, L₃; M₃)`;
* associativity (`Smith.cupHom_assoc`) for pairings satisfying an associativity law;
* the unit `1 ∈ H⁰(K; R)` (`Smith.unitClass`, `Smith.cupHom_unitClass`);
* compatibility with coefficient maps (`Smith.cupHom_coefficients`);
* vanishing above the dimension of `K` (`Smith.relCohomology_eq_zero_of_dimLE`).

The naturality of the product for all simplicial maps, which need not preserve the vertex orders,
is in `TopComb.Smith.CupNaturality`.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex TauCeti Finset Finsupp AbstractSimplicialComplex

namespace TopComb.Smith

universe u v w

section Pairing

open TauCeti.ChainComplex

variable {R : Type v} [CommRing R]

/-- **A pairing of cochain complexes**: bilinear maps
`Hom(A_p, M) × Hom(B_q, N) → Hom(E_n, P)` for `p + q = n`, satisfying the Leibniz rule
`(φ ∪ ψ) ∘ ∂ = (φ ∘ ∂) ∪ ψ + (−1)ᵖ φ ∪ (ψ ∘ ∂)`. -/
structure CochainPairing (A B E : ChainComplex (ModuleCat.{w} R) ℕ) (M N P : ModuleCat.{w} R) where
  /-- The bilinear maps on cochains. -/
  toFun : ∀ p q n : ℕ, p + q = n → (A.X p ⟶ M) →ₗ[R] (B.X q ⟶ N) →ₗ[R] (E.X n ⟶ P)
  /-- The Leibniz rule. -/
  leibniz : ∀ (p q n : ℕ) (h : p + q = n) (φ : A.X p ⟶ M) (ψ : B.X q ⟶ N),
    E.d (n + 1) n ≫ toFun p q n h φ ψ =
      toFun (p + 1) q (n + 1) (by omega) (A.d (p + 1) p ≫ φ) ψ +
        ((-1 : ℤ) ^ p) • toFun p (q + 1) (n + 1) (by omega) φ (B.d (q + 1) q ≫ ψ)

namespace CochainPairing

variable {A B E : ChainComplex (ModuleCat.{w} R) ℕ} {M N P : ModuleCat.{w} R}
  (F : CochainPairing A B E M N P)

/-- The pairing as a bilinear map of the cochain modules of the complexes `Hom(-, -)`. -/
def toFunHom (p q n : ℕ) (h : p + q = n) :
    (A.linearYonedaObj R M).X p →ₗ[R] (B.linearYonedaObj R N).X q →ₗ[R]
      (E.linearYonedaObj R P).X n :=
  F.toFun p q n h

theorem leibnizHom (p q n : ℕ) (h : p + q = n) (φ : (A.linearYonedaObj R M).X p)
    (ψ : (B.linearYonedaObj R N).X q) :
    E.d (n + 1) n ≫ F.toFunHom p q n h φ ψ =
      F.toFunHom (p + 1) q (n + 1) (by omega) (A.d (p + 1) p ≫ φ) ψ +
        ((-1 : ℤ) ^ p) • F.toFunHom p (q + 1) (n + 1) (by omega) φ (B.d (q + 1) q ≫ ψ) :=
  F.leibniz p q n h φ ψ

/-- Pairing with a fixed cocycle on the left, as a map of cocycles. -/
def cyclesLeft (p q n : ℕ) (h : p + q = n) (a : (A.linearYonedaObj R M).cycles p) :
    (B.linearYonedaObj R N).cycles q ⟶ (E.linearYonedaObj R P).cycles n :=
  (E.linearYonedaObj R P).liftCycles
    (ModuleCat.ofHom ((F.toFunHom p q n h ((A.linearYonedaObj R M).iCycles p a)) ∘ₗ
      ((B.linearYonedaObj R N).iCycles q).hom)) (n + 1) (by simp) (by
        ext b
        have := F.leibnizHom p q n h ((A.linearYonedaObj R M).iCycles p a)
          ((B.linearYonedaObj R N).iCycles q b)
        rw [d_comp_linearYonedaObj_iCycles, d_comp_linearYonedaObj_iCycles, LinearMap.map_zero₂,
          map_zero, smul_zero, add_zero] at this
        exact this)

theorem iCycles_cyclesLeft (p q n : ℕ) (h : p + q = n) (a : (A.linearYonedaObj R M).cycles p)
    (b : (B.linearYonedaObj R N).cycles q) :
    (E.linearYonedaObj R P).iCycles n (F.cyclesLeft p q n h a b) =
      F.toFunHom p q n h ((A.linearYonedaObj R M).iCycles p a)
        ((B.linearYonedaObj R N).iCycles q b) :=
  ConcreteCategory.congr_hom ((E.linearYonedaObj R P).liftCycles_i _ _ _ _) b

/-- **The pairing of cocycles**: the pairing of the underlying cochains, a cocycle by the
Leibniz rule. -/
def cycles (p q n : ℕ) (h : p + q = n) :
    (A.linearYonedaObj R M).cycles p →ₗ[R] (B.linearYonedaObj R N).cycles q →ₗ[R]
      (E.linearYonedaObj R P).cycles n where
  toFun a := (F.cyclesLeft p q n h a).hom
  map_add' a a' := by
    ext b
    apply HomologicalComplex.moduleCat_iCycles_injective
    simp only [LinearMap.add_apply, map_add, iCycles_cyclesLeft, toFunHom]
    exact LinearMap.map_add₂ (F.toFun p q n h) _ _ _
  map_smul' r a := by
    ext b
    apply HomologicalComplex.moduleCat_iCycles_injective
    simp only [LinearMap.smul_apply, map_smul, iCycles_cyclesLeft, toFunHom, RingHom.id_apply]
    exact LinearMap.map_smul₂ (F.toFun p q n h) _ _ _

/-- On underlying cochains, the pairing of cocycles is the pairing of cochains. -/
@[simp]
theorem iCycles_cycles (p q n : ℕ) (h : p + q = n) (a : (A.linearYonedaObj R M).cycles p)
    (b : (B.linearYonedaObj R N).cycles q) :
    (E.linearYonedaObj R P).iCycles n (F.cycles p q n h a b) =
      F.toFun p q n h ((A.linearYonedaObj R M).iCycles p a)
        ((B.linearYonedaObj R N).iCycles q b) :=
  F.iCycles_cyclesLeft p q n h a b

/-- A cocycle paired with a coboundary is a coboundary. -/
theorem homologyπ_cycles_toCycles_right (p q n : ℕ) (h : p + q = n)
    (a : (A.linearYonedaObj R M).cycles p) (i : ℕ) (x : (B.linearYonedaObj R N).X i) :
    (E.linearYonedaObj R P).homologyπ n
      (F.cycles p q n h a ((B.linearYonedaObj R N).toCycles i q x)) = 0 := by
  by_cases hiq : (ComplexShape.up ℕ).Rel i q
  · obtain rfl : i + 1 = q := hiq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + i, by omega⟩
    have key : F.cycles p (i + 1) (m + 1) h a
        ((B.linearYonedaObj R N).toCycles i (i + 1) x) =
        ((-1 : ℤ) ^ p) • (E.linearYonedaObj R P).toCycles m (m + 1)
          (F.toFunHom p i m (by omega) ((A.linearYonedaObj R M).iCycles p a) x) := by
      have hd := F.leibnizHom p i m (by omega) ((A.linearYonedaObj R M).iCycles p a) x
      rw [d_comp_linearYonedaObj_iCycles, LinearMap.map_zero₂, zero_add] at hd
      apply HomologicalComplex.moduleCat_iCycles_injective
      rw [iCycles_cycles, map_zsmul, linearYonedaObj_iCycles_toCycles_apply,
        linearYonedaObj_iCycles_toCycles_apply]
      change F.toFunHom p (i + 1) (m + 1) h _ _ = _
      rw [hd, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rw [key, map_zsmul, linearYonedaObj_homologyπ_toCycles_apply, smul_zero]
  · rw [(B.linearYonedaObj R N).toCycles_eq_zero hiq]
    simp

/-- A coboundary paired with a cocycle is a coboundary. -/
theorem homologyπ_cycles_toCycles_left (p q n : ℕ) (h : p + q = n) (i : ℕ)
    (x : (A.linearYonedaObj R M).X i) (b : (B.linearYonedaObj R N).cycles q) :
    (E.linearYonedaObj R P).homologyπ n
      (F.cycles p q n h ((A.linearYonedaObj R M).toCycles i p x) b) = 0 := by
  by_cases hip : (ComplexShape.up ℕ).Rel i p
  · obtain rfl : i + 1 = p := hip
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨i + q, by omega⟩
    have key : F.cycles (i + 1) q (m + 1) h
        ((A.linearYonedaObj R M).toCycles i (i + 1) x) b =
        (E.linearYonedaObj R P).toCycles m (m + 1)
          (F.toFunHom i q m (by omega) x ((B.linearYonedaObj R N).iCycles q b)) := by
      have hd := F.leibnizHom i q m (by omega) x ((B.linearYonedaObj R N).iCycles q b)
      rw [d_comp_linearYonedaObj_iCycles, map_zero, smul_zero, add_zero] at hd
      apply HomologicalComplex.moduleCat_iCycles_injective
      rw [iCycles_cycles, linearYonedaObj_iCycles_toCycles_apply,
        linearYonedaObj_iCycles_toCycles_apply]
      exact hd.symm
    rw [key, linearYonedaObj_homologyπ_toCycles_apply]
  · rw [(A.linearYonedaObj R M).toCycles_eq_zero hip]
    simp

/-- Pairing on the left with a fixed cocycle, on cohomology. -/
def homologyLeft (p q n : ℕ) (h : p + q = n) (a : (A.linearYonedaObj R M).cycles p) :
    (B.linearYonedaObj R N).homology q ⟶ (E.linearYonedaObj R P).homology n :=
  (CokernelCofork.IsColimit.desc' ((B.linearYonedaObj R N).homologyIsCokernel _ q rfl)
    (ModuleCat.ofHom (F.cycles p q n h a) ≫ (E.linearYonedaObj R P).homologyπ n)
    (by
      ext x
      exact F.homologyπ_cycles_toCycles_right p q n h a _ x)).1

theorem homologyLeft_homologyπ (p q n : ℕ) (h : p + q = n)
    (a : (A.linearYonedaObj R M).cycles p) (b : (B.linearYonedaObj R N).cycles q) :
    (F.homologyLeft p q n h a).hom ((B.linearYonedaObj R N).homologyπ q b) =
      (E.linearYonedaObj R P).homologyπ n (F.cycles p q n h a b) := by
  unfold homologyLeft
  exact ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc'
    ((B.linearYonedaObj R N).homologyIsCokernel _ q rfl)
    (ModuleCat.ofHom (F.cycles p q n h a) ≫ (E.linearYonedaObj R P).homologyπ n) _).2 b

/-- Pairing with a fixed cocycle on the left, as a linear function of that cocycle. -/
def cyclesHomology (p q n : ℕ) (h : p + q = n) :
    (A.linearYonedaObj R M).cycles p ⟶
      ModuleCat.of R
        ((B.linearYonedaObj R N).homology q →ₗ[R] (E.linearYonedaObj R P).homology n) :=
  ModuleCat.ofHom (X := (A.linearYonedaObj R M).cycles p)
    { toFun a := (F.homologyLeft p q n h a).hom
      map_add' a a' := LinearMap.ext fun β ↦ by
        obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q β
        simp only [homologyLeft_homologyπ, map_add, LinearMap.add_apply]
      map_smul' r a := LinearMap.ext fun β ↦ by
        obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q β
        simp only [homologyLeft_homologyπ, LinearMap.smul_apply, RingHom.id_apply]
        rw [map_smul, LinearMap.smul_apply, map_smul] }

theorem toCycles_comp_cyclesHomology (p q n : ℕ) (h : p + q = n) :
    (A.linearYonedaObj R M).toCycles ((ComplexShape.up ℕ).prev p) p ≫
      F.cyclesHomology p q n h = 0 := by
  ext x : 2
  refine LinearMap.ext fun β ↦ ?_
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q β
  exact (F.homologyLeft_homologyπ p q n h _ b).trans
    (F.homologyπ_cycles_toCycles_left p q n h _ x b)

/-- **The pairing on cohomology** `Hᵖ(Hom(A, M)) × H^q(Hom(B, N)) → Hⁿ(Hom(E, P))`, `p + q = n`:
the class of `a ∪ b` on the classes of cocycles `a` and `b`
(`Smith.CochainPairing.homologyPairing_homologyπ`). -/
def homologyPairing (p q n : ℕ) (h : p + q = n) :
    (A.linearYonedaObj R M).homology p →ₗ[R] (B.linearYonedaObj R N).homology q →ₗ[R]
      (E.linearYonedaObj R P).homology n :=
  (CokernelCofork.IsColimit.desc' ((A.linearYonedaObj R M).homologyIsCokernel _ p rfl)
    (F.cyclesHomology p q n h) (F.toCycles_comp_cyclesHomology p q n h)).1.hom

/-- **The pairing on classes of cocycles** is the class of the pairing of the cocycles. -/
@[simp]
theorem homologyPairing_homologyπ (p q n : ℕ) (h : p + q = n)
    (a : (A.linearYonedaObj R M).cycles p) (b : (B.linearYonedaObj R N).cycles q) :
    F.homologyPairing p q n h ((A.linearYonedaObj R M).homologyπ p a)
        ((B.linearYonedaObj R N).homologyπ q b) =
      (E.linearYonedaObj R P).homologyπ n (F.cycles p q n h a b) := by
  have hfac := ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc'
    ((A.linearYonedaObj R M).homologyIsCokernel _ p rfl) (F.cyclesHomology p q n h)
    (F.toCycles_comp_cyclesHomology p q n h)).2 a
  rw [homologyPairing, ← homologyLeft_homologyπ]
  exact LinearMap.congr_fun hfac _

end CochainPairing

end Pairing

section Sequences

variable {ι : Type u}

/-- The tuple `[w 0, …, w p]` of a vertex sequence `w`. -/
def seqSeg (p : ℕ) (w : ℕ → ι) : Fin (p + 1) → ι :=
  fun i => w i

/-- The vertex sequence `w` with the entry at position `j` deleted. -/
def seqDel (j : ℕ) (w : ℕ → ι) : ℕ → ι :=
  fun i => if i < j then w i else w (i + 1)

/-- A vertex tuple `[g 0, …, g m]` as a vertex sequence, constant after position `m`. -/
def seqExt {m : ℕ} (g : Fin (m + 1) → ι) : ℕ → ι :=
  fun i => g ⟨min i m, by omega⟩

theorem seqSeg_congr {p : ℕ} {w w' : ℕ → ι} (h : ∀ i ≤ p, w i = w' i) :
    seqSeg p w = seqSeg p w' :=
  funext fun i => h i (Nat.lt_succ_iff.mp i.2)

theorem seqExt_apply_of_le {m : ℕ} (g : Fin (m + 1) → ι) {i : ℕ} (hi : i ≤ m) :
    seqExt g i = g ⟨i, by omega⟩ := by
  simp only [seqExt, Nat.min_eq_left hi]

theorem seqSeg_seqExt {m : ℕ} (g : Fin (m + 1) → ι) : seqSeg m (seqExt g) = g :=
  funext fun i => by rw [seqSeg, seqExt_apply_of_le g (Nat.lt_succ_iff.mp i.2)]

/-- The value of `j.succAbove` on `i`, as a natural number. -/
theorem val_succAbove_eq_ite {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    (j.succAbove i : ℕ) = if (i : ℕ) < j then (i : ℕ) else (i : ℕ) + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h), Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h), Fin.val_succ]

theorem seqSeg_comp_succAbove {p : ℕ} (w : ℕ → ι) (j : Fin (p + 2)) :
    seqSeg (p + 1) w ∘ j.succAbove = seqSeg p (seqDel j w) := by
  funext i
  simp only [Function.comp_apply, seqSeg, seqDel, val_succAbove_eq_ite]
  split_ifs <;> rfl

theorem seqExt_comp_succAbove {n : ℕ} (g : Fin (n + 2) → ι) (j : Fin (n + 2)) {i : ℕ}
    (hi : i ≤ n) : seqExt (g ∘ j.succAbove) i = seqDel j (seqExt g) i := by
  rw [seqExt_apply_of_le _ hi, Function.comp_apply, seqDel]
  split_ifs with h
  · rw [seqExt_apply_of_le g (by omega)]
    congr 1
    ext
    rw [val_succAbove_eq_ite, ite_eq_left h]
  · rw [seqExt_apply_of_le g (by omega)]
    congr 1
    ext
    rw [val_succAbove_eq_ite, ite_eq_right h]

theorem image_seqSeg (p : ℕ) (w : ℕ → ι) [DecidableEq ι] :
    univ.image (seqSeg p w) = (range (p + 1)).image w := by
  ext v
  simp only [mem_image, mem_univ, true_and, mem_range, seqSeg]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

theorem image_range_seqExt {m : ℕ} (g : Fin (m + 1) → ι) [DecidableEq ι] :
    (range (m + 1)).image (seqExt g) = univ.image g := by
  rw [← image_seqSeg, seqSeg_seqExt]

end Sequences

section Tuples

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}

/-- A cochain `Hom(Cₚ(K, L), M)` as a linear map on the relative chains. -/
def cochainHom {p : ℕ} (φ : (relChainComplex K L R).X p ⟶ M) : RelChain K L R p →ₗ[R] M :=
  φ.hom

theorem cochainHom_comp {N : ModuleCat.{max u v} R} {p : ℕ}
    (φ : (relChainComplex K L R).X p ⟶ M) (g : M ⟶ N) :
    cochainHom (φ ≫ g) = g.hom ∘ₗ cochainHom φ :=
  rfl

theorem cochainHom_add {p : ℕ} (φ φ' : (relChainComplex K L R).X p ⟶ M) :
    cochainHom (φ + φ') = cochainHom φ + cochainHom φ' :=
  rfl

theorem cochainHom_smul {p : ℕ} (r : R) (φ : (relChainComplex K L R).X p ⟶ M) :
    cochainHom (r • φ) = r • cochainHom φ :=
  rfl

theorem cochainHom_zsmul {p : ℕ} (m : ℤ) (φ : (relChainComplex K L R).X p ⟶ M) :
    cochainHom (m • φ) = m • cochainHom φ :=
  rfl

theorem cochainHom_zero {p : ℕ} :
    cochainHom (0 : (relChainComplex K L R).X p ⟶ M) = 0 :=
  rfl

/-- **Cochains are determined by their values on the cells.** -/
theorem cochain_ext {p : ℕ} {φ φ' : (relChainComplex K L R).X p ⟶ M}
    (h : ∀ c : RelCell K L p, cochainHom φ (single c 1) = cochainHom φ' (single c 1)) :
    φ = φ' :=
  ModuleCat.hom_ext (lhom_ext' fun c => LinearMap.ext_ring (h c))

/-- The coboundary of a cochain is its composite with the boundary. -/
theorem cochainHom_d_comp {p : ℕ} (φ : (relChainComplex K L R).X p ⟶ M) :
    cochainHom ((relChainComplex K L R).d (p + 1) p ≫ φ) =
      cochainHom φ ∘ₗ RelChain.boundary R p := by
  rw [relChainComplex_d_eq]
  rfl

/-- The pull-back of a cochain along a simplicial map is its composite with the induced map. -/
theorem cochainHom_map_comp {κ : Type u} [LinearOrder κ] {K' : AbstractSimplicialComplex κ}
    {L' : PreAbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    {p : ℕ} (φ : (relChainComplex K' L' R).X p ⟶ M) :
    cochainHom ((relChainComplexMap R f hf).f p ≫ φ) = cochainHom φ ∘ₗ RelChain.map R f hf p :=
  rfl

/-- **The value of a cochain on a vertex tuple** `[g 0, …, g p]`: its value on the chain of the
tuple (TauCeti's `OrderedSimplicialChain.tupleChain`, the signed cell spanned by the tuple, or
`0`), projected to `C_p(K, L)`. -/
def tupleEval {p : ℕ} (φ : (relChainComplex K L R).X p ⟶ M) (g : Fin (p + 1) → ι) : M :=
  cochainHom φ (RelChain.proj R L p (OrderedSimplicialChain.tupleChain (K := K) R g))

theorem tupleEval_add {p : ℕ} (φ φ' : (relChainComplex K L R).X p ⟶ M) (g : Fin (p + 1) → ι) :
    tupleEval (φ + φ') g = tupleEval φ g + tupleEval φ' g :=
  rfl

theorem tupleEval_smul {p : ℕ} (r : R) (φ : (relChainComplex K L R).X p ⟶ M)
    (g : Fin (p + 1) → ι) : tupleEval (r • φ) g = r • tupleEval φ g :=
  rfl

theorem tupleEval_zero {p : ℕ} (g : Fin (p + 1) → ι) :
    tupleEval (0 : (relChainComplex K L R).X p ⟶ M) g = 0 :=
  rfl

/-- The value of a cochain on the increasing enumeration of a cell. -/
theorem tupleEval_vertexEmbedding {p : ℕ} (φ : (relChainComplex K L R).X p ⟶ M)
    (c : RelCell K L p) : tupleEval φ c.cell.vertexEmbedding = cochainHom φ (single c 1) := by
  rw [tupleEval, OrderedSimplicialChain.tupleChain_vertexEmbedding,
    RelChain.proj_single_of_notMem c.notMem]

/-- **A cochain vanishes on the tuples of the subcomplex.** -/
theorem tupleEval_eq_zero_of_mem {p : ℕ} (φ : (relChainComplex K L R).X p ⟶ M)
    {g : Fin (p + 1) → ι} (hg : univ.image g ∈ L) : tupleEval φ g = 0 := by
  rw [tupleEval]
  by_cases hK : univ.image g ∈ K
  · by_cases hinj : Function.Injective g
    · obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hK
      have hc : c.1.1 ∈ L := by
        rw [← c.image_vertexEmbedding]
        convert hg using 1
        ext v
        simp only [mem_image, mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨a, ha⟩ => ⟨σ.symm a, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨σ a, ha⟩⟩
      rw [OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul,
        RelChain.proj_single_of_mem hc, smul_zero, map_zero]
    · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero, map_zero]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem hK, map_zero, map_zero]

/-- **The coboundary on tuples**: `(δφ)[g 0, …, g (p+1)] = Σⱼ (−1)ʲ φ[g with g j deleted]` for a
tuple spanning a face of `K`. -/
theorem tupleEval_d {p : ℕ} (φ : (relChainComplex K L R).X p ⟶ M) {g : Fin (p + 2) → ι}
    (hg : univ.image g ∈ K) :
    tupleEval ((relChainComplex K L R).d (p + 1) p ≫ φ) g =
      ∑ j : Fin (p + 2), (-1 : R) ^ (j : ℕ) • tupleEval φ (g ∘ j.succAbove) := by
  rw [tupleEval, cochainHom_d_comp, LinearMap.comp_apply]
  have h := LinearMap.congr_fun (RelChain.boundary_comp_proj (K := K) (L := L) R p)
    (OrderedSimplicialChain.tupleChain (K := K) R g)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [h, OrderedSimplicialChain.boundary_tupleChain hg, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul]
  rfl

/-- The coboundary on the initial segments of a vertex sequence. -/
theorem tupleEval_d_seqSeg {p : ℕ} (φ : (relChainComplex K L R).X p ⟶ M) (w : ℕ → ι)
    (hw : (range (p + 2)).image w ∈ K) :
    tupleEval ((relChainComplex K L R).d (p + 1) p ≫ φ) (seqSeg (p + 1) w) =
      ∑ j ∈ range (p + 2), (-1 : R) ^ j • tupleEval φ (seqSeg p (seqDel j w)) := by
  rw [tupleEval_d φ (by rwa [image_seqSeg]), ← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : R) ^ j • tupleEval φ (seqSeg p (seqDel j w)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [seqSeg_comp_succAbove]

/-- The value of a pulled-back cochain on a tuple is the value on the image tuple. -/
theorem tupleEval_map {κ : Type u} [LinearOrder κ] {K' : AbstractSimplicialComplex κ}
    {L' : PreAbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    {p : ℕ} (φ : (relChainComplex K' L' R).X p ⟶ M) (g : Fin (p + 1) → ι)
    (hg : univ.image g ∈ K) :
    tupleEval ((relChainComplexMap R f hf).f p ≫ φ) g = tupleEval φ (f ∘ g) := by
  rw [tupleEval, tupleEval, cochainHom_map_comp, LinearMap.comp_apply]
  have h := LinearMap.congr_fun (RelChain.map_comp_proj (R := R) (n := p) f hf)
    (OrderedSimplicialChain.tupleChain (K := K) R g)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [h, OrderedSimplicialChain.map_tupleChain f hg]

/-- The value of a cochain followed by a coefficient map. -/
theorem tupleEval_comp {N : ModuleCat.{max u v} R} {p : ℕ} (φ : (relChainComplex K L R).X p ⟶ M)
    (g : M ⟶ N) (t : Fin (p + 1) → ι) : tupleEval (φ ≫ g) t = g.hom (tupleEval φ t) :=
  rfl

end Tuples

/-- The sign `(−1)ᵖ` acts on a module over a ring through the integers or through the ring. -/
theorem neg_one_pow_zsmul (R : Type v) [Ring R] {N : Type w} [AddCommGroup N] [Module R N]
    (p : ℕ) (m : N) : ((-1 : ℤ) ^ p) • m = ((-1 : R) ^ p) • m := by
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

section Cup

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L₁ L₂ L₃ : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **The Alexander–Whitney product on a vertex sequence**: `μ(φ[w 0, …, w p],
ψ[w p, …, w (p+q)])`. -/
def seqCup {p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) (w : ℕ → ι) : M₃ :=
  μ (tupleEval φ (seqSeg p w)) (tupleEval ψ (seqSeg q fun i => w (p + i)))

theorem seqCup_congr {p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) {w w' : ℕ → ι} (h : ∀ i ≤ p + q, w i = w' i) :
    seqCup μ φ ψ w = seqCup μ φ ψ w' := by
  rw [seqCup, seqCup, seqSeg_congr (fun i hi => h i (by omega)),
    seqSeg_congr (w := fun i => w (p + i)) (fun i hi => h (p + i) (by omega))]

/-- **The Leibniz rule on vertex sequences**: for a sequence whose first `p + q + 2` entries span
a face, `Σⱼ (−1)ʲ (φ ∪ ψ)(w with w j deleted) = (δφ ∪ ψ)(w) + (−1)ᵖ (φ ∪ δψ)(w)`. -/
theorem seqCup_leibniz {p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) (w : ℕ → ι)
    (hw : (range (p + q + 2)).image w ∈ K) :
    ∑ j ∈ range (p + q + 2), (-1 : R) ^ j • seqCup μ φ ψ (seqDel j w) =
      seqCup μ ((relChainComplex K L₁ R).d (p + 1) p ≫ φ) ψ w +
        (-1 : R) ^ p • seqCup μ φ ((relChainComplex K L₂ R).d (q + 1) q ≫ ψ) w := by
  classical
  have hsub : ∀ s : Finset ι, s.Nonempty → s ⊆ (range (p + q + 2)).image w → s ∈ K :=
    fun s hs hsw => K.isRelLowerSet_faces.mem_of_le hw hsw hs
  have hw₁ : (range (p + 2)).image w ∈ K := hsub _ (by simp) (image_subset_image
    (range_subset_range.mpr (by omega)))
  have hw₂ : (range (q + 2)).image (fun i => w (p + i)) ∈ K := by
    refine hsub _ (by simp) fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨p + i, by simp only [mem_range] at hi ⊢; omega, rfl⟩
  -- the terms of the left side, deleting in the front or in the back
  have hfront : ∀ j < p + 1, seqCup μ φ ψ (seqDel j w) =
      μ (tupleEval φ (seqSeg p (seqDel j w))) (tupleEval ψ (seqSeg q fun i => w (p + 1 + i))) := by
    intro j hj
    have e : (seqSeg q fun i => seqDel j w (p + i)) = seqSeg q fun i => w (p + 1 + i) :=
      seqSeg_congr fun i _ => by
        simp only [seqDel, show ¬ p + i < j by omega, ↓reduceIte]
        congr 1
        omega
    rw [seqCup, e]
  have hback : ∀ i < q + 1, seqCup μ φ ψ (seqDel (p + 1 + i) w) =
      μ (tupleEval φ (seqSeg p w))
        (tupleEval ψ (seqSeg q (seqDel (i + 1) fun k => w (p + k)))) := by
    intro i hi
    have e₁ : seqSeg p (seqDel (p + 1 + i) w) = seqSeg p w :=
      seqSeg_congr fun k hk => by simp only [seqDel, show k < p + 1 + i by omega, ↓reduceIte]
    have e₂ : (seqSeg q fun k => seqDel (p + 1 + i) w (p + k)) =
        seqSeg q (seqDel (i + 1) fun k => w (p + k)) :=
      seqSeg_congr fun k _ => by
        simp only [seqDel]
        split_ifs <;> first | rfl | omega
    rw [seqCup, e₁, e₂]
  have e₁ : seqSeg p (seqDel (p + 1) w) = seqSeg p w :=
    seqSeg_congr fun i hi => by simp only [seqDel, show i < p + 1 by omega, ↓reduceIte]
  have e₂ : (seqSeg q (seqDel 0 fun k => w (p + k))) = seqSeg q fun i => w (p + 1 + i) :=
    seqSeg_congr fun i _ => by
      simp only [seqDel, Nat.not_lt_zero, ↓reduceIte]
      congr 1
      omega
  rw [show p + q + 2 = (p + 1) + (q + 1) by omega, Finset.sum_range_add]
  have S₁ : ∑ j ∈ range (p + 1), (-1 : R) ^ j • seqCup μ φ ψ (seqDel j w) =
      ∑ j ∈ range (p + 1), (-1 : R) ^ j •
        μ (tupleEval φ (seqSeg p (seqDel j w))) (tupleEval ψ (seqSeg q fun i => w (p + 1 + i))) :=
    Finset.sum_congr rfl fun j hj => by rw [hfront j (mem_range.mp hj)]
  have S₂ : ∑ i ∈ range (q + 1), (-1 : R) ^ (p + 1 + i) • seqCup μ φ ψ (seqDel (p + 1 + i) w) =
      ∑ i ∈ range (q + 1), ((-1 : R) ^ p * (-1) ^ (i + 1)) •
        μ (tupleEval φ (seqSeg p w)) (tupleEval ψ (seqSeg q (seqDel (i + 1) fun k => w (p + k)))) :=
    Finset.sum_congr rfl fun i hi => by
      rw [hback i (mem_range.mp hi), ← pow_add]
      congr 2
      omega
  have T₁ : seqCup μ ((relChainComplex K L₁ R).d (p + 1) p ≫ φ) ψ w =
      ∑ j ∈ range (p + 1), (-1 : R) ^ j •
        μ (tupleEval φ (seqSeg p (seqDel j w))) (tupleEval ψ (seqSeg q fun i => w (p + 1 + i))) +
      (-1 : R) ^ (p + 1) •
        μ (tupleEval φ (seqSeg p w)) (tupleEval ψ (seqSeg q fun i => w (p + 1 + i))) := by
    rw [seqCup, tupleEval_d_seqSeg φ w hw₁, map_sum, LinearMap.sum_apply, Finset.sum_range_succ,
      e₁]
    simp only [map_smul, LinearMap.smul_apply]
  have T₂ : seqCup μ φ ((relChainComplex K L₂ R).d (q + 1) q ≫ ψ) w =
      μ (tupleEval φ (seqSeg p w)) (tupleEval ψ (seqSeg q fun i => w (p + 1 + i))) +
      ∑ i ∈ range (q + 1), (-1 : R) ^ (i + 1) •
        μ (tupleEval φ (seqSeg p w))
          (tupleEval ψ (seqSeg q (seqDel (i + 1) fun k => w (p + k)))) := by
    rw [seqCup, tupleEval_d_seqSeg ψ _ hw₂, map_sum, Finset.sum_range_succ', e₂, pow_zero,
      one_smul, add_comm]
    simp only [map_smul]
  rw [S₁, S₂, T₁, T₂, smul_add, Finset.smul_sum]
  simp only [smul_smul]
  rw [pow_succ, mul_neg_one, neg_smul]
  abel

/-- **The Alexander–Whitney product on absolute chains**: the cell `v₀ < ⋯ < vₙ` goes to
`μ(φ[v₀, …, v_p], ψ[v_p, …, vₙ])`. -/
def cupAbs {p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) (n : ℕ) : (RealizationCell K n →₀ R) →ₗ[R] M₃ :=
  linearCombination R fun c => seqCup μ φ ψ (seqExt c.vertexEmbedding)

@[simp]
theorem cupAbs_single {p q n : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) (c : RealizationCell K n) (r : R) :
    cupAbs μ φ ψ n (single c r) = r • seqCup μ φ ψ (seqExt c.vertexEmbedding) :=
  linearCombination_single _ _ _

variable (L₃) in
/-- **The cup product of cochains** `φ ∪ ψ ∈ Hom(Cⁿ(K, L₃), M₃)` of `φ ∈ Hom(Cᵖ(K, L₁), M₁)`
and `ψ ∈ Hom(C^q(K, L₂), M₂)`: `(φ ∪ ψ)[v₀, …, vₙ] = μ(φ[v₀, …, v_p], ψ[v_p, …, vₙ])` on the
cells `v₀ < ⋯ < vₙ` not in `L₃`, for `p + q = n` (Alexander–Whitney). -/
def cupCochain (n : ℕ) {p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) : (relChainComplex K L₃ R).X n ⟶ M₃ :=
  ModuleCat.ofHom (cupAbs μ φ ψ n ∘ₗ RelChain.incl R n)

theorem cochainHom_cupCochain {n p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    cochainHom (cupCochain L₃ μ n φ ψ) = cupAbs μ φ ψ n ∘ₗ RelChain.incl R n :=
  rfl

theorem cupCochain_single {n p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) (c : RelCell K L₃ n) (r : R) :
    cochainHom (cupCochain L₃ μ n φ ψ) (single c r) =
      r • seqCup μ φ ψ (seqExt c.cell.vertexEmbedding) := by
  rw [cochainHom_cupCochain, LinearMap.comp_apply, RelChain.incl_single, cupAbs_single]

/-- The faces of `K` in `L₃` lie in `L₁` or in `L₂`. -/
def CupCompatible (K : AbstractSimplicialComplex ι) (L₁ L₂ L₃ : PreAbstractSimplicialComplex ι) :
    Prop :=
  ∀ s ∈ K, s ∈ L₃ → s ∈ L₁ ∨ s ∈ L₂

/-- **The product vanishes on the cells of `L₃`.** -/
theorem cupAbs_single_of_mem (hL : CupCompatible K L₁ L₂ L₃) {n p q : ℕ} (h : p + q = n)
    (φ : (relChainComplex K L₁ R).X p ⟶ M₁) (ψ : (relChainComplex K L₂ R).X q ⟶ M₂)
    {c : RealizationCell K n} (hc : c.1.1 ∈ L₃) (r : R) : cupAbs μ φ ψ n (single c r) = 0 := by
  classical
  subst h
  rw [cupAbs_single, seqCup]
  have hsub : ∀ (L : PreAbstractSimplicialComplex ι), c.1.1 ∈ L → ∀ s : Finset ι, s.Nonempty →
      s ⊆ c.1.1 → s ∈ L := fun L hL s hs hsc => L.isRelLowerSet_faces.mem_of_le hL hsc hs
  have himage : ∀ i, seqExt c.vertexEmbedding i ∈ c.1.1 := fun i => c.vertexEmbedding_mem _
  rcases hL _ c.1.2 hc with h₁ | h₂
  · rw [tupleEval_eq_zero_of_mem φ (hsub L₁ h₁ _ (by simp) fun v hv => ?_), map_zero,
      LinearMap.zero_apply, smul_zero]
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    exact himage _
  · rw [tupleEval_eq_zero_of_mem ψ (hsub L₂ h₂ _ (by simp) fun v hv => ?_), map_zero,
      smul_zero]
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    exact himage _

/-- The product is unchanged by forgetting the cells of `L₃`. -/
theorem cupAbs_comp_incl_proj (hL : CupCompatible K L₁ L₂ L₃) {n p q : ℕ} (h : p + q = n)
    (φ : (relChainComplex K L₁ R).X p ⟶ M₁) (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    cupAbs μ φ ψ n ∘ₗ RelChain.incl R n ∘ₗ RelChain.proj R L₃ n = cupAbs μ φ ψ n :=
  RelChain.comp_incl_proj _ fun _ hc r => cupAbs_single_of_mem μ hL h φ ψ hc r

/-- **The Leibniz rule for the cup product of cochains**: `(φ ∪ ψ) ∘ ∂ = (φ ∘ ∂) ∪ ψ +
(−1)ᵖ φ ∪ (ψ ∘ ∂)`. -/
theorem cupCochain_leibniz (hL : CupCompatible K L₁ L₂ L₃) {n p q : ℕ} (h : p + q = n)
    (φ : (relChainComplex K L₁ R).X p ⟶ M₁) (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    (relChainComplex K L₃ R).d (n + 1) n ≫ cupCochain L₃ μ n φ ψ =
      cupCochain L₃ μ (n + 1) ((relChainComplex K L₁ R).d (p + 1) p ≫ φ) ψ +
        ((-1 : ℤ) ^ p) •
          cupCochain L₃ μ (n + 1) φ ((relChainComplex K L₂ R).d (q + 1) q ≫ ψ) := by
  subst h
  refine cochain_ext fun c => ?_
  have hc : (range (p + q + 2)).image (seqExt c.cell.vertexEmbedding) ∈ K := by
    rw [image_range_seqExt, c.cell.image_vertexEmbedding]
    exact c.cell.1.2
  rw [cochainHom_d_comp, cochainHom_add, cochainHom_zsmul, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.smul_apply, cupCochain_single, cupCochain_single, one_smul,
    one_smul, neg_one_pow_zsmul R, ← seqCup_leibniz μ φ ψ _ hc]
  rw [cochainHom_cupCochain, LinearMap.comp_apply, RelChain.boundary, LinearMap.comp_apply,
    LinearMap.comp_apply, RelChain.incl_single]
  have key := LinearMap.congr_fun (cupAbs_comp_incl_proj μ hL rfl φ ψ)
    (OrderedSimplicialChain.boundary R (p + q) (single c.cell 1))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at key
  rw [key, OrderedSimplicialChain.boundary_single, map_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => (-1 : R) ^ j • seqCup μ φ ψ
      (seqDel j (seqExt c.cell.vertexEmbedding)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, cupAbs_single, one_smul, RealizationCell.vertexEmbedding_face]
  congr 1
  exact seqCup_congr μ φ ψ fun i hi => seqExt_comp_succAbove _ j hi

/-- **The cup product as a pairing of cochain complexes** (`Smith.CochainPairing`). -/
def cupPairing (hL : CupCompatible K L₁ L₂ L₃) :
    CochainPairing (relChainComplex K L₁ R) (relChainComplex K L₂ R) (relChainComplex K L₃ R)
      M₁ M₂ M₃ where
  toFun p q n _ := LinearMap.mk₂ R (fun φ ψ => cupCochain L₃ μ n φ ψ)
    (fun φ φ' ψ => cochain_ext fun c => by
      rw [cochainHom_add, LinearMap.add_apply]
      simp only [cupCochain_single, seqCup, tupleEval_add, map_add, LinearMap.add_apply,
        smul_add])
    (fun s φ ψ => cochain_ext fun c => by
      rw [cochainHom_smul, LinearMap.smul_apply]
      simp only [cupCochain_single, seqCup, tupleEval_smul, map_smul, LinearMap.smul_apply,
        smul_comm (1 : R) s])
    (fun φ ψ ψ' => cochain_ext fun c => by
      rw [cochainHom_add, LinearMap.add_apply]
      simp only [cupCochain_single, seqCup, tupleEval_add, map_add, smul_add])
    (fun s φ ψ => cochain_ext fun c => by
      rw [cochainHom_smul, LinearMap.smul_apply]
      simp only [cupCochain_single, seqCup, tupleEval_smul, map_smul, smul_comm (1 : R) s])
  leibniz p q n h φ ψ := cupCochain_leibniz μ hL h φ ψ

@[simp]
theorem cupPairing_toFun (hL : CupCompatible K L₁ L₂ L₃) {p q n : ℕ} (h : p + q = n)
    (φ : (relChainComplex K L₁ R).X p ⟶ M₁) (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    (cupPairing μ hL).toFun p q n h φ ψ = cupCochain L₃ μ n φ ψ :=
  rfl

omit [LinearOrder ι] in
/-- A nonempty subset of a face is a face. -/
theorem image_mem_of_subset {s t : Finset ι} (ht : t ∈ K) (hst : s ⊆ t) (hs : s.Nonempty) :
    s ∈ K :=
  K.isRelLowerSet_faces.mem_of_le ht hst hs

theorem seqExt_mem_image {m : ℕ} (g : Fin (m + 1) → ι) (i : ℕ) : seqExt g i ∈ univ.image g :=
  mem_image_of_mem g (mem_univ _)

/-- The tuples cut out of the sequence of a tuple span faces of `K`. -/
theorem image_seqSeg_shift_mem {m : ℕ} {g : Fin (m + 1) → ι} (hK : univ.image g ∈ K)
    (a l : ℕ) : univ.image (seqSeg l fun i => seqExt g (a + i)) ∈ K := by
  refine image_mem_of_subset hK (fun v hv => ?_) (univ_nonempty.image _)
  obtain ⟨i, -, rfl⟩ := mem_image.mp hv
  exact seqExt_mem_image g _

/-- The tuples cut out of the sequence of an increasing tuple are increasing. -/
theorem strictMono_seqSeg_shift {m : ℕ} {g : Fin (m + 1) → ι} (hg : StrictMono g) {a l : ℕ}
    (h : a + l ≤ m) : StrictMono (seqSeg l fun i => seqExt g (a + i)) := by
  intro i j hij
  simp only [seqSeg]
  rw [seqExt_apply_of_le g (by omega), seqExt_apply_of_le g (by omega)]
  exact hg (by simp only [Fin.mk_lt_mk]; exact Nat.add_lt_add_left hij a)

/-- The initial tuples of the sequence of an increasing tuple are increasing. -/
theorem strictMono_seqSeg {m : ℕ} {g : Fin (m + 1) → ι} (hg : StrictMono g) {l : ℕ}
    (h : l ≤ m) : StrictMono (seqSeg l (seqExt g)) := by
  have := strictMono_seqSeg_shift hg (a := 0) (l := l) (by omega)
  simpa only [zero_add] using this

theorem image_seqSeg_mem {m : ℕ} {g : Fin (m + 1) → ι} (hK : univ.image g ∈ K) (l : ℕ) :
    univ.image (seqSeg l (seqExt g)) ∈ K := by
  have := image_seqSeg_shift_mem hK 0 l
  simpa only [zero_add] using this

omit [LinearOrder ι] in
theorem seqSeg_seqExt_seqSeg (v : ℕ → ι) {l k : ℕ} (h : k ≤ l) :
    seqSeg k (seqExt (seqSeg l v)) = seqSeg k v :=
  seqSeg_congr fun i hi => by rw [seqExt_apply_of_le _ (by omega)]; rfl

omit [LinearOrder ι] in
theorem seqSeg_shift_seqExt_seqSeg (v : ℕ → ι) {l a k : ℕ} (h : a + k ≤ l) :
    (seqSeg k fun i => seqExt (seqSeg l v) (a + i)) = seqSeg k fun i => v (a + i) :=
  seqSeg_congr fun i hi => by rw [seqExt_apply_of_le _ (by omega)]; rfl

/-- **The product on an increasing tuple** spanning a face is the Alexander–Whitney formula. -/
theorem tupleEval_cupCochain (hL : CupCompatible K L₁ L₂ L₃) {n p q : ℕ} (h : p + q = n)
    (φ : (relChainComplex K L₁ R).X p ⟶ M₁) (ψ : (relChainComplex K L₂ R).X q ⟶ M₂)
    {g : Fin (n + 1) → ι} (hg : StrictMono g) (hK : univ.image g ∈ K) :
    tupleEval (cupCochain L₃ μ n φ ψ) g = seqCup μ φ ψ (seqExt g) := by
  let c : RealizationCell K n :=
    ⟨⟨univ.image g, hK⟩, by rw [card_image_of_injective _ hg.injective, card_fin]⟩
  have hc : (c.vertexEmbedding : Fin (n + 1) → ι) = g :=
    (Finset.orderEmbOfFin_unique c.2 c.vertexEmbedding_mem c.strictMono_vertexEmbedding).trans
      (Finset.orderEmbOfFin_unique c.2 (fun x => mem_image_of_mem g (mem_univ x)) hg).symm
  rw [tupleEval, cochainHom_cupCochain, LinearMap.comp_apply]
  have key := LinearMap.congr_fun (cupAbs_comp_incl_proj μ hL h φ ψ)
    (OrderedSimplicialChain.tupleChain (K := K) R g)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at key
  rw [key, ← hc, OrderedSimplicialChain.tupleChain_vertexEmbedding, cupAbs_single, one_smul]

/-- **Associativity of the cup product of cochains**, for pairings with
`μ (μ₁₂ a b) c = μ' a (μ₂₃ b c)`. -/
theorem cupCochain_assoc {L₁₂ L₂₃ L₁₂₃ : PreAbstractSimplicialComplex ι}
    {M₁₂ M₂₃ M : ModuleCat.{max u v} R} (μ₁₂ : M₁ →ₗ[R] M₂ →ₗ[R] M₁₂)
    (μ₂₃ : M₂ →ₗ[R] M₃ →ₗ[R] M₂₃) (μ : M₁₂ →ₗ[R] M₃ →ₗ[R] M) (μ' : M₁ →ₗ[R] M₂₃ →ₗ[R] M)
    (hμ : ∀ a b c, μ (μ₁₂ a b) c = μ' a (μ₂₃ b c)) (h₁₂ : CupCompatible K L₁ L₂ L₁₂)
    (h₂₃ : CupCompatible K L₂ L₃ L₂₃) {p q r m s n : ℕ} (hm : p + q = m) (hn : m + r = n)
    (hs : q + r = s) (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) (χ : (relChainComplex K L₃ R).X r ⟶ M₃) :
    cupCochain L₁₂₃ μ n (cupCochain L₁₂ μ₁₂ m φ ψ) χ =
      cupCochain L₁₂₃ μ' n φ (cupCochain L₂₃ μ₂₃ s ψ χ) := by
  subst hm hn hs
  refine cochain_ext fun c => ?_
  have hmono := c.cell.strictMono_vertexEmbedding
  have hK : univ.image c.cell.vertexEmbedding ∈ K := by
    rw [c.cell.image_vertexEmbedding]
    exact c.cell.1.2
  rw [cupCochain_single, cupCochain_single, one_smul, one_smul, seqCup, seqCup,
    tupleEval_cupCochain μ₁₂ h₁₂ rfl φ ψ (strictMono_seqSeg hmono (by omega))
      (image_seqSeg_mem hK _),
    tupleEval_cupCochain μ₂₃ h₂₃ rfl ψ χ (strictMono_seqSeg_shift hmono (by omega))
      (image_seqSeg_shift_mem hK p _), seqCup, seqCup, hμ,
    seqSeg_seqExt_seqSeg _ (by omega), seqSeg_shift_seqExt_seqSeg _ (by omega),
    seqSeg_seqExt_seqSeg _ (by omega), seqSeg_shift_seqExt_seqSeg _ (by omega)]
  simp only [add_assoc]

end Cup

section Coefficients

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L₁ L₂ L₃ : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ N₁ N₂ N₃ : ModuleCat.{max u v} R}

/-- **The product commutes with coefficient maps** compatible with the pairings. -/
theorem cupCochain_comp (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (μ' : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (g₁ : M₁ ⟶ N₁)
    (g₂ : M₂ ⟶ N₂) (g₃ : M₃ ⟶ N₃) (hμ : ∀ a b, μ' (g₁.hom a) (g₂.hom b) = g₃.hom (μ a b))
    {n p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    cupCochain L₃ μ' n (φ ≫ g₁) (ψ ≫ g₂) = cupCochain L₃ μ n φ ψ ≫ g₃ := by
  refine cochain_ext fun c => ?_
  rw [cochainHom_comp, LinearMap.comp_apply, cupCochain_single, cupCochain_single, seqCup,
    seqCup, tupleEval_comp, tupleEval_comp, hμ, map_smul]

end Coefficients

section Unit

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R]

variable (R) in
/-- **The coefficient pairing of an `R`-module** `M`: `R × M → M`, `(r, m) ↦ r m`, with `R` as
the module `Smith.fieldCoeff R`. -/
def smulPairing (M : ModuleCat.{max u v} R) :
    Smith.fieldCoeff.{v, u} R →ₗ[R] M →ₗ[R] M :=
  LinearMap.lsmul R M ∘ₗ ULift.moduleEquiv.toLinearMap

@[simp]
theorem smulPairing_apply (M : ModuleCat.{max u v} R) (a : ULift.{u} R) (m : M) :
    smulPairing R M a m = a.down • m :=
  rfl

variable (K L R) in
/-- **The unit cochain** `1 ∈ Hom(C₀(K, L), R)`, the value `1` on every vertex. -/
def unitCochain : (relChainComplex K L R).X 0 ⟶ Smith.fieldCoeff.{v, u} R :=
  ModuleCat.ofHom (linearCombination R fun _ => (1 : ULift.{u} R))

/-- The unit cochain takes the value `1` on every vertex when `L` has no faces. -/
theorem tupleEval_unitCochain (hL : ∀ s, s ∉ L) (g : Fin 1 → ι) :
    tupleEval (unitCochain K L R) g = 1 := by
  have hinj : Function.Injective g := fun a b _ => Subsingleton.elim a b
  have hK : univ.image g ∈ K := by
    rw [show univ.image g = {g 0} by ext; simp [Fin.fin_one_eq_zero]]
    exact K.singleton_mem _
  obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hK
  have hσ : σ = 1 := Equiv.ext fun x => Fin.ext (by
    have := (σ x).isLt
    have := x.isLt
    simp only [Equiv.Perm.coe_one, id_eq]
    omega)
  rw [tupleEval, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, hσ,
    Equiv.Perm.sign_one, one_smul, RelChain.proj_single_of_notMem (hL _)]
  exact linearCombination_single _ _ _ |>.trans (one_smul _ _)

/-- The unit cochain is a cocycle when `L` has no faces. -/
theorem d_comp_unitCochain (hL : ∀ s, s ∉ L) :
    (relChainComplex K L R).d 1 0 ≫ unitCochain K L R = 0 := by
  refine cochain_ext fun c => ?_
  rw [cochainHom_d_comp, LinearMap.comp_apply, RelChain.boundary_single, Fin.sum_univ_two,
    RelChain.proj_single_of_notMem (hL _), RelChain.proj_single_of_notMem (hL _), cochainHom_zero,
    LinearMap.zero_apply, map_add, map_smul, map_smul]
  simp [cochainHom, unitCochain]

variable (K L R) in
/-- **The unit class** `1 ∈ H⁰(K, L; R)` for a pre-complex `L` without faces. -/
def unitClass (hL : ∀ s, s ∉ L) : relCohomology K L R (Smith.fieldCoeff.{v, u} R) 0 :=
  (relCochainComplex K L R _).homologyπ 0
    ((relCochainComplex K L R _).moduleCatCyclesMk (unitCochain K L R) 1 (by simp)
      (d_comp_unitCochain hL))

/-- **The unit cochain is a left unit** for the product with the coefficient pairing. -/
theorem cupCochain_unitCochain {L₂ : PreAbstractSimplicialComplex ι} (hL : ∀ s, s ∉ L)
    {M : ModuleCat.{max u v} R} {q : ℕ} (ψ : (relChainComplex K L₂ R).X q ⟶ M) :
    cupCochain L₂ (smulPairing R M) q (unitCochain K L R) ψ = ψ := by
  refine cochain_ext fun c => ?_
  rw [cupCochain_single, one_smul, seqCup, tupleEval_unitCochain hL, smulPairing_apply,
    ULift.one_down, one_smul]
  simp only [zero_add]
  rw [seqSeg_seqExt, tupleEval_vertexEmbedding]

/-- **The unit cochain is a right unit** for the product of `R`-valued cochains. -/
theorem cochain_cupCochain_unitCochain {L₁ : PreAbstractSimplicialComplex ι} (hL : ∀ s, s ∉ L)
    {p : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ Smith.fieldCoeff.{v, u} R) :
    cupCochain L₁ (smulPairing R _) p φ (unitCochain K L R) = φ := by
  refine cochain_ext fun c => ?_
  rw [cupCochain_single, one_smul, seqCup, tupleEval_unitCochain hL, smulPairing_apply,
    seqSeg_seqExt, tupleEval_vertexEmbedding]
  exact ULift.ext (mul_one _)

end Unit

section Cohomology

open TauCeti.ChainComplex

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L₁ L₂ L₃ : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **The cup product in simplicial cohomology**
`Hᵖ(K, L₁; M₁) × H^q(K, L₂; M₂) → Hⁿ(K, L₃; M₃)`, `p + q = n`, for an `R`-bilinear pairing
`μ : M₁ × M₂ → M₃` and subcomplexes with every face of `K` in `L₃` lying in `L₁` or in `L₂`: the
class of the Alexander–Whitney product of cocycles. -/
def cupHom (hL : CupCompatible K L₁ L₂ L₃) {p q n : ℕ} (h : p + q = n) :
    relCohomology K L₁ R M₁ p →ₗ[R] relCohomology K L₂ R M₂ q →ₗ[R] relCohomology K L₃ R M₃ n :=
  (cupPairing μ hL).homologyPairing p q n h

/-- **The cup product of classes of cocycles** is the class of the product cocycle. -/
theorem cupHom_homologyπ (hL : CupCompatible K L₁ L₂ L₃) {p q n : ℕ} (h : p + q = n)
    (a : (relCochainComplex K L₁ R M₁).cycles p) (b : (relCochainComplex K L₂ R M₂).cycles q) :
    cupHom μ hL h ((relCochainComplex K L₁ R M₁).homologyπ p a)
        ((relCochainComplex K L₂ R M₂).homologyπ q b) =
      (relCochainComplex K L₃ R M₃).homologyπ n ((cupPairing μ hL).cycles p q n h a b) :=
  (cupPairing μ hL).homologyPairing_homologyπ p q n h a b

theorem iCycles_cupPairing_cycles (hL : CupCompatible K L₁ L₂ L₃) {p q n : ℕ} (h : p + q = n)
    (a : (relCochainComplex K L₁ R M₁).cycles p) (b : (relCochainComplex K L₂ R M₂).cycles q) :
    (relCochainComplex K L₃ R M₃).iCycles n ((cupPairing μ hL).cycles p q n h a b) =
      cupCochain L₃ μ n ((relCochainComplex K L₁ R M₁).iCycles p a)
        ((relCochainComplex K L₂ R M₂).iCycles q b) :=
  (cupPairing μ hL).iCycles_cycles p q n h a b

/-- **Associativity of the cup product** in simplicial cohomology, for pairings with
`μ (μ₁₂ a b) c = μ' a (μ₂₃ b c)`. -/
theorem cupHom_assoc {L₁₂ L₂₃ L₁₂₃ : PreAbstractSimplicialComplex ι}
    {M₁₂ M₂₃ M : ModuleCat.{max u v} R} (μ₁₂ : M₁ →ₗ[R] M₂ →ₗ[R] M₁₂)
    (μ₂₃ : M₂ →ₗ[R] M₃ →ₗ[R] M₂₃) (μ : M₁₂ →ₗ[R] M₃ →ₗ[R] M) (μ' : M₁ →ₗ[R] M₂₃ →ₗ[R] M)
    (hμ : ∀ a b c, μ (μ₁₂ a b) c = μ' a (μ₂₃ b c)) (h₁₂ : CupCompatible K L₁ L₂ L₁₂)
    (h₂₃ : CupCompatible K L₂ L₃ L₂₃) (h : CupCompatible K L₁₂ L₃ L₁₂₃)
    (h' : CupCompatible K L₁ L₂₃ L₁₂₃) {p q r m s n : ℕ} (hm : p + q = m) (hn : m + r = n)
    (hs : q + r = s) (hn' : p + s = n) (x : relCohomology K L₁ R M₁ p)
    (y : relCohomology K L₂ R M₂ q) (z : relCohomology K L₃ R M₃ r) :
    cupHom μ h hn (cupHom μ₁₂ h₁₂ hm x y) z = cupHom μ' h' hn' x (cupHom μ₂₃ h₂₃ hs y z) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p x
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q y
  obtain ⟨c, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ r z
  rw [cupHom_homologyπ, cupHom_homologyπ, cupHom_homologyπ, cupHom_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [iCycles_cupPairing_cycles, iCycles_cupPairing_cycles, iCycles_cupPairing_cycles,
    iCycles_cupPairing_cycles]
  exact cupCochain_assoc μ₁₂ μ₂₃ μ μ' hμ h₁₂ h₂₃ hm hn hs _ _ _

/-- The class of the unit cochain. -/
theorem iCycles_unitClass {L : PreAbstractSimplicialComplex ι} (hL : ∀ s, s ∉ L) :
    ∃ a, (relCochainComplex K L R _).homologyπ 0 a = unitClass K L R hL ∧
      (relCochainComplex K L R _).iCycles 0 a = unitCochain K L R :=
  ⟨_, rfl, HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _⟩

/-- **The unit class is a left unit** for the cup product with the coefficient pairing. -/
theorem cupHom_unitClass {L : PreAbstractSimplicialComplex ι} (hL : ∀ s, s ∉ L)
    {M : ModuleCat.{max u v} R} (hL₂ : CupCompatible K L L₂ L₂) {q : ℕ}
    (y : relCohomology K L₂ R M q) :
    cupHom (smulPairing R M) hL₂ (zero_add q) (unitClass K L R hL) y = y := by
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q y
  obtain ⟨a, ha, ha'⟩ := iCycles_unitClass (K := K) (R := R) hL
  rw [← ha, cupHom_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [iCycles_cupPairing_cycles, ha']
  exact cupCochain_unitCochain hL _

/-- **The unit class is a right unit** for the cup product of `R`-valued classes. -/
theorem cupHom_unitClass_right {L : PreAbstractSimplicialComplex ι} (hL : ∀ s, s ∉ L)
    (hL₁ : CupCompatible K L₁ L L₁) {p : ℕ}
    (x : relCohomology K L₁ R (Smith.fieldCoeff.{v, u} R) p) :
    cupHom (smulPairing R _) hL₁ (add_zero p) x (unitClass K L R hL) = x := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p x
  obtain ⟨b, hb, hb'⟩ := iCycles_unitClass (K := K) (R := R) hL
  rw [← hb, cupHom_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [iCycles_cupPairing_cycles, hb']
  exact cochain_cupCochain_unitCochain hL _

/-- **The cup product commutes with coefficient maps** compatible with the pairings:
`g₃(x ∪ y) = g₁ x ∪ g₂ y` when `μ'(g₁ a, g₂ b) = g₃(μ(a, b))`. -/
theorem cupHom_coefficients {N₁ N₂ N₃ : ModuleCat.{max u v} R} (μ' : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (g₁ : M₁ ⟶ N₁) (g₂ : M₂ ⟶ N₂) (g₃ : M₃ ⟶ N₃)
    (hμ : ∀ a b, μ' (g₁.hom a) (g₂.hom b) = g₃.hom (μ a b)) (hL : CupCompatible K L₁ L₂ L₃)
    {p q n : ℕ} (h : p + q = n) (x : relCohomology K L₁ R M₁ p)
    (y : relCohomology K L₂ R M₂ q) :
    (HomologicalComplex.homologyMap ((relChainComplex K L₃ R).linearYonedaObjMap R g₃) n).hom
        (cupHom μ hL h x y) =
      cupHom μ' hL h
        ((HomologicalComplex.homologyMap ((relChainComplex K L₁ R).linearYonedaObjMap R g₁)
          p).hom x)
        ((HomologicalComplex.homologyMap ((relChainComplex K L₂ R).linearYonedaObjMap R g₂)
          q).hom y) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p x
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q y
  rw [cupHom_homologyπ, ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply,
    ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply,
    ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply, cupHom_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [iCycles_cupPairing_cycles, ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply,
    ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply,
    ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply,
    iCycles_cupPairing_cycles]
  exact (cupCochain_comp μ μ' g₁ g₂ g₃ hμ _ _).symm

/-- **Cohomology vanishes above the dimension**: if every face of `K` has at most `d + 1`
vertices, then `Hⁿ(K, L; M) = 0` for `n > d`. -/
theorem relCohomology_eq_zero_of_dimLE {L : PreAbstractSimplicialComplex ι}
    {M : ModuleCat.{max u v} R} {d n : ℕ} (hK : ∀ s ∈ K, s.card ≤ d + 1) (hn : d < n)
    (x : relCohomology K L R M n) : x = 0 := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n x
  have ha : a = 0 := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [map_zero]
    refine cochain_ext fun c => ?_
    have := hK _ c.cell.1.2
    rw [c.cell.2] at this
    omega
  rw [ha, map_zero]

end Cohomology

end TopComb.Smith
