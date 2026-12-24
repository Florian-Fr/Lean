module

public import TopComb.AdditiveInvariant.Over.OfCells
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinComplex
public import TopComb.HomotopyRepresentations.TorusJoins.ComplexCells
public import TopComb.HomotopyRepresentations.TorusJoins.QuotientDimension

/-!
# The equivariant cells of a join for a commutative group

Let `X` and `Y` have systems of equivariant cells for a compact commutative group `T`. The join of
a cell `T/K × Dᵖ` of `X` and a cell `T/L × D^q` of `Y` is the product of `T/K × T/L` with a disk.
With the diagonal action of `T`, the orbits of `T/K × T/L` are of the form `T/(K ∩ L)`, and the
orbit space is `T/KL`. A cell structure of `T/KL` gives a system of equivariant cells of the join.

The boundary of a disk of `T/KL` lies in cells which belong to disks of the same dimension of the
join, up to the dimension in `T/KL`; the boundary of the other disk lies in arbitrary cells of
smaller joins. Therefore the order of attachment is lexicographic.
-/

@[expose] public section

noncomputable section

open Set Topology Metric
open scoped unitInterval

universe u

namespace TopComb.GCellSystem

open PairJoin

variable {T : Type u} [CommGroup T] [TopologicalSpace T] {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction T X] [MulAction T Y]
  [ContinuousSMul T X] [ContinuousSMul T Y]
  (S : GCellSystem T X) (R : GCellSystem T Y)
  (O : ∀ a b, LiftedOrbitCells (S.iso a ⊔ R.iso b))

/-- The cells of the join. -/
abbrev JoinCell := S.Cell ⊕ R.Cell ⊕ Σ c : S.Cell × R.Cell, (O c.1 c.2).Cell

/-- The dimension of the join of two cells, without the part in `T/KL`. -/
def joinDim : JoinCell S R O → ℕ
  | .inl a => S.dim a
  | .inr (.inl b) => R.dim b
  | .inr (.inr ⟨(a, b), _⟩) => S.dim a + 1 + R.dim b

/-- The dimension of the part in `T/KL`. -/
def orbDim : JoinCell S R O → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr ⟨(a, b), i⟩) => (O a b).dim i

/-! ### Coordinates of the disks -/

section Coordinates

variable {p q r : ℕ}

/-- The coordinates in the first cell. -/
def crdL (z : CubeDisk (p + 1 + q + r)) : CubeDisk p := JoinDisk.left (prodCube rfl z).1

/-- The coordinates in the second cell. -/
def crdR (z : CubeDisk (p + 1 + q + r)) : CubeDisk q := JoinDisk.right (prodCube rfl z).1

/-- The join coordinate. -/
def crdW (z : CubeDisk (p + 1 + q + r)) : I := JoinDisk.weight (prodCube rfl z).1

/-- The coordinates in the orbit space. -/
def crdO (z : CubeDisk (p + 1 + q + r)) : CubeDisk r := (prodCube rfl z).2

theorem continuous_crdL : Continuous (crdL : CubeDisk (p + 1 + q + r) → CubeDisk p) :=
  JoinDisk.continuous_left.comp (continuous_fst.comp (prodCube rfl).continuous)

theorem continuous_crdR : Continuous (crdR : CubeDisk (p + 1 + q + r) → CubeDisk q) :=
  JoinDisk.continuous_right.comp (continuous_fst.comp (prodCube rfl).continuous)

theorem continuous_crdW : Continuous (crdW : CubeDisk (p + 1 + q + r) → I) :=
  JoinDisk.continuous_weight.comp (continuous_fst.comp (prodCube rfl).continuous)

theorem continuous_crdO : Continuous (crdO : CubeDisk (p + 1 + q + r) → CubeDisk r) :=
  continuous_snd.comp (prodCube rfl).continuous

theorem exists_crd (x : CubeDisk p) (y : CubeDisk q) (t : I) (u : CubeDisk r) :
    ∃ z : CubeDisk (p + 1 + q + r), crdL z = x ∧ crdR z = y ∧ crdW z = t ∧ crdO z = u := by
  obtain ⟨w, h₁, h₂, h₃⟩ := JoinDisk.exists_coords x t y
  refine ⟨(prodCube rfl).symm (w, u), ?_⟩
  rw [crdL, crdR, crdW, crdO, Homeomorph.apply_symm_apply]
  exact ⟨h₁, h₃, h₂, rfl⟩

theorem crd_ext {z w : CubeDisk (p + 1 + q + r)} (h₁ : crdL z = crdL w) (h₂ : crdR z = crdR w)
    (h₃ : crdW z = crdW w) (h₄ : crdO z = crdO w) : z = w :=
  (prodCube rfl).injective (Prod.ext (JoinDisk.ext h₁ h₃ h₂) h₄)

theorem norm_lt_one_iff_crd (z : CubeDisk (p + 1 + q + r)) : ‖z.1‖ < 1 ↔
    ‖(crdL z).1‖ < 1 ∧ ‖(crdR z).1‖ < 1 ∧ 0 < crdW z ∧ crdW z < 1 ∧ ‖(crdO z).1‖ < 1 := by
  rw [norm_prodCube rfl z, max_lt_iff, JoinDisk.norm_lt_one_iff]
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨h₁, h₃, (JoinDisk.weight_mem h₂).1, (JoinDisk.weight_mem h₂).2, h₄⟩
  · rintro ⟨h₁, h₃, h₂, h₂', h₄⟩
    exact ⟨⟨h₁, JoinDisk.abs_mid_lt h₂ h₂', h₃⟩, h₄⟩

end Coordinates

/-! ### The cells -/

omit [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y] [ContinuousSMul T X]
  [ContinuousSMul T Y] in
theorem smul_mk' (g : T) (x : X) (y : Y) (t : I) : g • mk' x y t = mk' (g • x) (g • y) t := rfl

/-- The disks of the join of two cells: the points `[φ(x), σ(u) ψ(y); t]`. -/
def joinMap (a : S.Cell) (b : R.Cell) (i : (O a b).Cell) :
    C(CubeDisk (S.dim a + 1 + R.dim b + (O a b).dim i), PairJoin X Y) where
  toFun z := mk' (S.chr a (crdL z)) ((O a b).chr i (crdO z) • R.chr b (crdR z)) (crdW z)
  continuous_toFun := continuous_mk'.comp
    (((S.chr a).continuous.comp continuous_crdL).prodMk
      (((((O a b).chr i).continuous.comp continuous_crdO).smul
        ((R.chr b).continuous.comp continuous_crdR)).prodMk continuous_crdW))

variable {S R}

omit [ContinuousSMul T X] in
/-- Every point of the join of two orbits lies in the orbit of a point of a disk. -/
theorem exists_joinMap (a : S.Cell) (b : R.Cell) (x : CubeDisk (S.dim a))
    (y : CubeDisk (R.dim b)) (s t : T) (w : I) :
    ∃ (i : (O a b).Cell) (z : _) (g : T),
      g • joinMap S R O a b i z = mk' (s • S.chr a x) (t • R.chr b y) w := by
  obtain ⟨i, u, h⟩ := (O a b).cover (s⁻¹ * t)
  obtain ⟨k, hk, l, hl, hkl⟩ := Subgroup.mem_sup.mp h
  obtain ⟨z, h₁, h₂, h₃, h₄⟩ := exists_crd x y w u
  refine ⟨i, z, s * k, ?_⟩
  change (s * k) • mk' (S.chr a (crdL z)) ((O a b).chr i (crdO z) • R.chr b (crdR z)) (crdW z) = _
  rw [smul_mk', h₁, h₂, h₃, h₄, mul_smul, S.smul_chr a k hk, smul_smul]
  congr 1
  have ht : t = s * k * (O a b).chr i u * l := by
    rw [mul_assoc s, mul_assoc s, mul_right_comm k, hkl, mul_comm ((O a b).chr i u)⁻¹,
      inv_mul_cancel_right, mul_inv_cancel_left]
  rw [ht, mul_smul _ l, R.smul_chr b l hl]

omit [ContinuousSMul T X] in
theorem joinMap_cell {a a' : S.Cell} {b b' : R.Cell} {i : (O a b).Cell} {j : (O a' b').Cell}
    {z z' : _} (hz : ‖z.1‖ < 1) (hz' : ‖z'.1‖ < 1) (g : T)
    (h : g • joinMap S R O a b i z = joinMap S R O a' b' j z') : a = a' ∧ b = b' := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := (norm_lt_one_iff_crd z).mp hz
  obtain ⟨h₁', h₂', h₃', h₄', -⟩ := (norm_lt_one_iff_crd z').mp hz'
  have e₁ : g • S.chr a (crdL z) = S.chr a' (crdL z') := fst_congr h h₃ h₃'
  have e₂ : g • (O a b).chr i (crdO z) • R.chr b (crdR z) =
    (O a' b').chr j (crdO z') • R.chr b' (crdR z') := snd_congr h h₄ h₄'
  refine ⟨S.eq_of_smul_eq g h₁ h₁' e₁, R.eq_of_smul_eq
    (((O a' b').chr j (crdO z'))⁻¹ * (g * (O a b).chr i (crdO z))) h₂ h₂' ?_⟩
  rw [mul_smul, inv_smul_eq_iff, mul_smul]
  exact e₂

omit [ContinuousSMul T X] in
theorem joinMap_orbit {a : S.Cell} {b : R.Cell} {i j : (O a b).Cell}
    {z z' : _} (hz : ‖z.1‖ < 1) (hz' : ‖z'.1‖ < 1) (g : T)
    (h : g • joinMap S R O a b i z = joinMap S R O a b j z') : i = j ∧ g ∈ S.iso a ∧
      ((O a b).chr j (crdO z'))⁻¹ * (g * (O a b).chr i (crdO z)) ∈ R.iso b ∧
      ((O a b).chr i (crdO z))⁻¹ * (O a b).chr j (crdO z') ∈ S.iso a ⊔ R.iso b ∧
      crdL z = crdL z' ∧ crdR z = crdR z' ∧ crdW z = crdW z' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := (norm_lt_one_iff_crd z).mp hz
  obtain ⟨h₁', h₂', h₃', h₄', h₅'⟩ := (norm_lt_one_iff_crd z').mp hz'
  have e₁ : g • S.chr a (crdL z) = S.chr a (crdL z') := fst_congr h h₃ h₃'
  have e₂ : g • (O a b).chr i (crdO z) • R.chr b (crdR z) =
    (O a b).chr j (crdO z') • R.chr b (crdR z') := snd_congr h h₄ h₄'
  obtain ⟨hx, hg⟩ := S.injective g h₁ h₁' e₁
  obtain ⟨hy, hk⟩ := R.injective
    (((O a b).chr j (crdO z'))⁻¹ * (g * (O a b).chr i (crdO z))) h₂ h₂' (by
      rw [mul_smul, inv_smul_eq_iff, mul_smul]
      exact e₂)
  have hm : ((O a b).chr i (crdO z))⁻¹ * (O a b).chr j (crdO z') ∈ S.iso a ⊔ R.iso b := by
    refine Subgroup.mem_sup.mpr ⟨g, hg, _, inv_mem hk, ?_⟩
    rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, mul_left_comm g, mul_inv_cancel_left]
  exact ⟨(O a b).eq_of_mem h₅ h₅' hm, hg, hk, hm, hx, hy, congrArg PairJoin.wt h⟩

omit [ContinuousSMul T X] in
theorem joinMap_injective {a : S.Cell} {b : R.Cell} {i : (O a b).Cell}
    {x y : _} (hx : ‖x.1‖ < 1) (hy : ‖y.1‖ < 1) (g : T)
    (h : g • joinMap S R O a b i x = joinMap S R O a b i y) :
    x = y ∧ g ∈ S.iso a ⊓ R.iso b := by
  obtain ⟨-, hg, hk, hm, h₁, h₂, h₃⟩ := joinMap_orbit O hx hy g h
  have h₄ := (O a b).injective ((norm_lt_one_iff_crd x).mp hx).2.2.2.2
    ((norm_lt_one_iff_crd y).mp hy).2.2.2.2 hm
  refine ⟨crd_ext h₁ h₂ h₃ h₄, hg, ?_⟩
  rwa [h₄, mul_comm g, inv_mul_cancel_left] at hk

variable (S R)

/-- **The equivariant cells of a join**, for a commutative group. Every dimension of a cell of an
orbit space is assumed to be at most `M`. -/
def join {M : ℕ} (hS : ∀ a, S.rank a = S.dim a) (hR : ∀ b, R.rank b = R.dim b)
    (hM : ∀ a b, (O a b).rank ≤ M) : GCellSystem T (PairJoin X Y) where
  Cell := JoinCell S R O
  dim c := joinDim S R O c + orbDim S R O c
  rank c := joinDim S R O c * (M + 1) + orbDim S R O c
  iso
    | .inl a => S.iso a
    | .inr (.inl b) => R.iso b
    | .inr (.inr ⟨(a, b), _⟩) => S.iso a ⊓ R.iso b
  isClosed_iso := by
    rintro (a | b | ⟨⟨a, b⟩, i⟩)
    · exact S.isClosed_iso a
    · exact R.isClosed_iso b
    · exact (S.isClosed_iso a).inter (R.isClosed_iso b)
  chr
    | .inl a => (inl X Y).comp (S.chr a)
    | .inr (.inl b) => (inr X Y).comp (R.chr b)
    | .inr (.inr ⟨(a, b), i⟩) => joinMap S R O a b i
  smul_chr := by
    rintro (a | b | ⟨⟨a, b⟩, i⟩) h hh x
    · exact (CellSystem.inl_smul h _).symm.trans (congrArg _ (S.smul_chr a h hh x))
    · exact (CellSystem.inr_smul h _).symm.trans (congrArg _ (R.smul_chr b h hh x))
    · change h • mk' _ _ _ = mk' _ _ _
      rw [smul_mk', S.smul_chr a h hh.1, smul_comm, R.smul_chr b h hh.2]
  eq_of_smul_eq := by
    rintro (a | b | ⟨⟨a, b⟩, i⟩) (a' | b' | ⟨⟨a', b'⟩, i'⟩) x y g hx hy h
    · rw [S.eq_of_smul_eq g hx hy (fst_congr h zero_lt_one zero_lt_one)]
    · exact (one_ne_zero (congrArg PairJoin.wt h)).elim
    · exact (((norm_lt_one_iff_crd y).mp hy).2.2.2.1.ne (congrArg PairJoin.wt h).symm).elim
    · exact (zero_ne_one (congrArg PairJoin.wt h)).elim
    · rw [R.eq_of_smul_eq g hx hy (snd_congr h zero_lt_one zero_lt_one)]
    · exact (((norm_lt_one_iff_crd y).mp hy).2.2.1.ne (congrArg PairJoin.wt h)).elim
    · exact (((norm_lt_one_iff_crd x).mp hx).2.2.2.1.ne (congrArg PairJoin.wt h)).elim
    · exact (((norm_lt_one_iff_crd x).mp hx).2.2.1.ne (congrArg PairJoin.wt h).symm).elim
    · obtain ⟨rfl, rfl⟩ := joinMap_cell O hx hy g h
      rw [(joinMap_orbit O hx hy g h).1]
  injective := by
    rintro (a | b | ⟨⟨a, b⟩, i⟩) x y g hx hy h
    · exact S.injective g hx hy (fst_congr h zero_lt_one zero_lt_one)
    · exact R.injective g hx hy (snd_congr h zero_lt_one zero_lt_one)
    · exact joinMap_injective O hx hy g h
  boundary := by
    have hfin (a : S.Cell) (b : R.Cell) :
        (range fun i => (.inr (.inr ⟨(a, b), i⟩) : JoinCell S R O)).Finite := by
      have := (O a b).finite
      exact finite_range _
    have hlt {m n i j : ℕ} (h : m < n) (hi : i ≤ M) : m * (M + 1) + i < n * (M + 1) + j := by
      have := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    rintro (a | b | ⟨⟨a, b⟩, i⟩)
    · obtain ⟨F, hF, h⟩ := S.boundary a
      refine ⟨Sum.inl '' F, hF.image _, fun x hx => ?_⟩
      obtain ⟨d, hd, hda, g, y, hy⟩ := h x hx
      rw [hS, hS] at hda
      exact ⟨.inl d, ⟨d, hd, rfl⟩, hlt hda (Nat.zero_le _), g, y,
        (CellSystem.inl_smul g _).symm.trans (congrArg (inl X Y) hy)⟩
    · obtain ⟨F, hF, h⟩ := R.boundary b
      refine ⟨(fun d => .inr (.inl d)) '' F, hF.image _, fun x hx => ?_⟩
      obtain ⟨d, hd, hda, g, y, hy⟩ := h x hx
      rw [hR, hR] at hda
      exact ⟨.inr (.inl d), ⟨d, hd, rfl⟩, hlt hda (Nat.zero_le _), g, y,
        (CellSystem.inr_smul g _).symm.trans (congrArg (inr X Y) hy)⟩
    · obtain ⟨F, hF, h⟩ := S.boundary a
      obtain ⟨E, hE, h'⟩ := R.boundary b
      refine ⟨{.inl a, .inr (.inl b)} ∪ (range (fun i => .inr (.inr ⟨(a, b), i⟩)) ∪
        ((⋃ d ∈ F, range fun i => .inr (.inr ⟨(d, b), i⟩)) ∪
          ⋃ d ∈ E, range fun i => .inr (.inr ⟨(a, d), i⟩))),
        (toFinite _).union ((hfin a b).union ((hF.biUnion fun d _ => hfin d b).union
          (hE.biUnion fun d _ => hfin a d))), fun z hz => ?_⟩
      let τ := (O a b).chr i (crdO z)
      by_cases h₀ : 0 < crdW z
      swap
      · refine ⟨.inr (.inl b), .inl (.inr rfl), hlt (show R.dim b < S.dim a + 1 + R.dim b by omega)
          (Nat.zero_le _), τ, crdR z, ?_⟩
        refine (CellSystem.inr_smul τ _).symm.trans ?_
        exact PairJoin.ext (le_antisymm unitInterval.nonneg' (not_lt.mp h₀))
          (fun h _ => (lt_irrefl _ h).elim) fun _ _ => rfl
      by_cases h₁ : crdW z < 1
      swap
      · refine ⟨.inl a, .inl (.inl rfl), hlt (show S.dim a < S.dim a + 1 + R.dim b by omega)
          (Nat.zero_le _), 1, crdL z, (one_smul _ _).trans ?_⟩
        exact PairJoin.ext (le_antisymm (not_lt.mp h₁) unitInterval.le_one')
          (fun _ _ => rfl) fun h _ => (lt_irrefl _ h).elim
      rcases (crdL z).norm_lt_one_or_eq_one with hx | hx
      swap
      · obtain ⟨d, hd, hda, g, x, hgx⟩ := h _ hx
        rw [hS, hS] at hda
        obtain ⟨j, w, k, hk⟩ := exists_joinMap O d b x (crdR z) g τ (crdW z)
        refine ⟨.inr (.inr ⟨(d, b), j⟩), .inr (.inr (.inl (mem_iUnion₂.mpr ⟨d, hd, j, rfl⟩))),
          hlt (show S.dim d + 1 + R.dim b < S.dim a + 1 + R.dim b by omega)
          (((O d b).dim_le j).trans (hM d b)), k, w, hk.trans ?_⟩
        rw [hgx]
        rfl
      rcases (crdR z).norm_lt_one_or_eq_one with hy | hy
      swap
      · obtain ⟨d, hd, hda, g, y, hgy⟩ := h' _ hy
        rw [hR, hR] at hda
        obtain ⟨j, w, k, hk⟩ := exists_joinMap O a d (crdL z) y 1 (τ * g) (crdW z)
        refine ⟨.inr (.inr ⟨(a, d), j⟩), .inr (.inr (.inr (mem_iUnion₂.mpr ⟨d, hd, j, rfl⟩))),
          hlt (show S.dim a + 1 + R.dim d < S.dim a + 1 + R.dim b by omega)
          (((O a d).dim_le j).trans (hM a d)), k, w, hk.trans ?_⟩
        rw [mul_smul, hgy, one_smul]
        rfl
      have hu : ‖(crdO z).1‖ = 1 := by
        refine (crdO z).norm_lt_one_or_eq_one.resolve_left fun hu => ?_
        exact hz.not_lt ((norm_lt_one_iff_crd z).mpr ⟨hx, hy, h₀, h₁, hu⟩)
      obtain ⟨j, u, hj, hm⟩ := (O a b).boundary i _ hu
      obtain ⟨k, hk, l, hl, hkl⟩ := Subgroup.mem_sup.mp hm
      obtain ⟨w, w₁, w₂, w₃, w₄⟩ := exists_crd (crdL z) (crdR z) (crdW z) u
      refine ⟨.inr (.inr ⟨(a, b), j⟩), .inr (.inl ⟨j, rfl⟩),
        Nat.add_lt_add_left hj _, k, w, ?_⟩
      change k • mk' _ ((O a b).chr j (crdO w) • R.chr b (crdR w)) _ = mk' _ (τ • _) _
      rw [smul_mk', w₁, w₂, w₃, w₄, S.smul_chr a k hk]
      congr 1
      have hτ : τ = k * (O a b).chr j u * l := by
        rw [mul_right_comm, hkl, mul_comm, mul_inv_cancel_left]
        rfl
      rw [hτ, mul_smul _ l, R.smul_chr b l hl, mul_smul]
      rfl
  cover p := by
    by_cases h₀ : 0 < p.wt
    · obtain ⟨a, g, x, hx⟩ := S.cover (p.fst h₀)
      by_cases h₁ : p.wt < 1
      · obtain ⟨b, g', y, hy⟩ := R.cover (p.snd h₁)
        obtain ⟨i, z, k, hk⟩ := exists_joinMap O a b x y g g' p.wt
        exact ⟨.inr (.inr ⟨(a, b), i⟩), k, z, hk.trans
          (PairJoin.ext rfl (fun _ _ => hx) fun _ _ => hy)⟩
      · exact ⟨.inl a, g, x, (CellSystem.inl_smul g _).symm.trans
          (PairJoin.ext (le_antisymm (not_lt.mp h₁) unitInterval.le_one')
          (fun _ _ => hx) fun h _ => (lt_irrefl _ h).elim)⟩
    · have h₁ : p.wt < 1 := lt_of_le_of_lt (not_lt.mp h₀) zero_lt_one
      obtain ⟨b, g, y, hy⟩ := R.cover (p.snd h₁)
      exact ⟨.inr (.inl b), g, y, (CellSystem.inr_smul g _).symm.trans
        (PairJoin.ext (le_antisymm unitInterval.nonneg' (not_lt.mp h₀))
        (fun h _ => (lt_irrefl _ h).elim) fun _ _ => hy)⟩

/-! ### Comparison with the join -/

section Compare

variable {M : ℕ} (hS : ∀ a, S.rank a = S.dim a) (hR : ∀ b, R.rank b = R.dim b)
  (hM : ∀ a b, (O a b).rank ≤ M)

omit [ContinuousSMul T X] in
theorem mem_closedCell_join {a : S.Cell} {b : R.Cell} {p : PairJoin X Y} (h : 0 < p.wt)
    (h' : p.wt < 1) (ha : p.fst h ∈ S.closedCell a) (hb : p.snd h' ∈ R.closedCell b) :
    ∃ i, p ∈ (S.join R O hS hR hM).closedCell (.inr (.inr ⟨(a, b), i⟩)) := by
  obtain ⟨⟨g, x⟩, hx⟩ := ha
  obtain ⟨⟨g', y⟩, hy⟩ := hb
  obtain ⟨i, z, k, hk⟩ := exists_joinMap O a b x y g g' p.wt
  exact ⟨i, (k, z), hk.trans (PairJoin.ext rfl (fun _ _ => hx) fun _ _ => hy)⟩

omit [ContinuousSMul T X] in
/-- The join of two finite unions of closed cells lies in a finite union of closed cells. -/
theorem exists_finite_join {F : Set S.Cell} {E : Set R.Cell} (hF : F.Finite) (hE : E.Finite) :
    ∃ D : Set (S.join R O hS hR hM).Cell, D.Finite ∧ ∀ p : PairJoin X Y,
      (∀ h, ∃ a ∈ F, p.fst h ∈ S.closedCell a) → (∀ h, ∃ b ∈ E, p.snd h ∈ R.closedCell b) →
        ∃ c ∈ D, p ∈ (S.join R O hS hR hM).closedCell c := by
  refine ⟨Sum.inl '' F ∪ ((fun b => .inr (.inl b)) '' E ∪
    ⋃ c ∈ F ×ˢ E, range fun i => .inr (.inr ⟨c, i⟩)), (hF.image _).union ((hE.image _).union
      ((hF.prod hE).biUnion fun c _ => ?_)), fun p hp hp' => ?_⟩
  · have := (O c.1 c.2).finite
    exact finite_range _
  by_cases h₀ : 0 < p.wt <;> by_cases h₁ : p.wt < 1
  · obtain ⟨a, ha, hpa⟩ := hp h₀
    obtain ⟨b, hb, hpb⟩ := hp' h₁
    obtain ⟨i, hi⟩ := S.mem_closedCell_join R O hS hR hM h₀ h₁ hpa hpb
    exact ⟨_, .inr (.inr (mem_iUnion₂.mpr ⟨(a, b), ⟨ha, hb⟩, i, rfl⟩)), hi⟩
  · obtain ⟨a, ha, x, hx⟩ := hp h₀
    exact ⟨_, .inl ⟨a, ha, rfl⟩, x, PairJoin.ext
      (le_antisymm (not_lt.mp h₁) unitInterval.le_one') (fun _ _ => hx)
      fun h _ => (lt_irrefl _ h).elim⟩
  · obtain ⟨b, hb, y, hy⟩ := hp' h₁
    exact ⟨_, .inr (.inl ⟨b, hb, rfl⟩), y, PairJoin.ext
      (le_antisymm unitInterval.nonneg' (not_lt.mp h₀)) (fun h _ => (lt_irrefl _ h).elim)
      fun _ _ => hy⟩
  · exact (h₀ (lt_of_lt_of_le zero_lt_one (not_lt.mp h₁))).elim

/-- The coordinates of the points of a closed cell of the join lie in compact sets. -/
theorem exists_compact_coords [CompactSpace T] (c : (S.join R O hS hR hM).Cell) :
    ∃ (L : Set X) (K : Set Y), IsCompact L ∧ IsCompact K ∧
      ∀ p ∈ (S.join R O hS hR hM).closedCell c, (∀ h, p.fst h ∈ L) ∧ ∀ h, p.snd h ∈ K := by
  rcases c with a | b | ⟨⟨a, b⟩, i⟩
  · refine ⟨_, ∅, S.isCompact_closedCell a, isCompact_empty, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨fun _ => ⟨x, rfl⟩, fun h => (lt_irrefl _ h).elim⟩
  · refine ⟨∅, _, isCompact_empty, R.isCompact_closedCell b, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨fun h => (lt_irrefl _ h).elim, fun _ => ⟨x, rfl⟩⟩
  · refine ⟨_, _, S.isCompact_closedCell a, R.isCompact_closedCell b, ?_⟩
    rintro _ ⟨⟨g, z⟩, rfl⟩
    exact ⟨fun _ => ⟨(g, crdL z), rfl⟩, fun _ => ⟨(g * (O a b).chr i (crdO z), crdR z),
      mul_smul _ _ _⟩⟩

variable [CompactSpace T] [T2Space X] [T2Space Y]

/-- **The join has the `T`-homotopy type of the space of its cells** with the weak topology, if the
identities of the factors are `T`-homotopic to maps with locally compact image. -/
theorem gHomotopyEquivalent_weak (hcS : S.CompactFinite) (hcR : R.CompactFinite) {f : GMap T X X}
    {g : GMap T Y Y} (hf : IsGHomotopic T (ContinuousMap.id X) f.1) (hfL : IsLocallyCompactMap f.1)
    (hg : IsGHomotopic T (ContinuousMap.id Y) g.1) (hgL : IsLocallyCompactMap g.1) :
    GHomotopyEquivalent T (S.join R O hS hR hM).Weak (PairJoin X Y) := by
  obtain ⟨F, hF, hF0, hF1⟩ := hf
  obtain ⟨K, hK, hK0, hK1⟩ := hg
  let W := (S.join R O hS hR hM).Weak
  let Φ : C(I × PairJoin X Y, PairJoin X Y) :=
    (mapHomotopy F K).comp ⟨fun q => (q.1, squashHomotopy q), by fun_prop⟩
  have hΦ0 : ∀ p, Φ (0, p) = p := fun p => by
    change mapHomotopy F K (0, squashHomotopy (0, p)) = p
    rw [squashHomotopy_zero]
    exact PairJoin.ext rfl (fun _ _ => hF0 _) fun _ _ => hK0 _
  have hΦG : ∀ (k : T) t p, Φ (t, k • p) = k • Φ (t, p) := fun k t p =>
    PairJoin.ext rfl (fun _ _ => hF k t _) fun _ _ => hK k t _
  have hfin : ∀ (L : Set X) (N : Set Y), IsCompact L → IsCompact N →
      ∃ D : Set (S.join R O hS hR hM).Cell, D.Finite ∧ ∀ p : PairJoin X Y, (∀ h, p.fst h ∈ L) →
        (∀ h, p.snd h ∈ N) → ∃ c ∈ D, p ∈ (S.join R O hS hR hM).closedCell c := fun L N hL hN => by
    obtain ⟨A, hA, hLA⟩ := hcS L hL
    obtain ⟨B, hB, hMB⟩ := hcR N hN
    obtain ⟨D, hD, h⟩ := S.exists_finite_join R O hS hR hM hA hB
    exact ⟨D, hD, fun p hp hp' => h p (fun h => hLA _ (hp h)) fun h => hMB _ (hp' h)⟩
  have hj : Continuous fun p => (show W from Φ (1, p)) := by
    refine (S.join R O hS hR hM).continuous_of_finite
      (show Continuous fun p => Φ (1, p) by fun_prop) fun p => ?_
    obtain ⟨U, hU, L, hL, hUL⟩ : ∃ U ∈ 𝓝 p, ∃ L : Set X, IsCompact L ∧
        ∀ q ∈ U, ∀ h, (Φ (1, q)).fst h ∈ L := by
      by_cases hp : (p.wt : ℝ) < 1 / 3
      · refine ⟨{q | (q.wt : ℝ) < 1 / 3}, (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp,
          ∅, isCompact_empty, fun q hq h => ?_⟩
        change 0 < squash (1, q.wt) at h
        rw [squash_one_low hq] at h
        exact (lt_irrefl _ h).elim
      · have hp' : 0 < p.wt := show (0 : ℝ) < p.wt by linarith
        obtain ⟨U, hU, L, hL, h⟩ := hfL (p.fst hp')
        obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
        refine ⟨_, (isOpen_fst hV).mem_nhds ⟨hp', hpV⟩, L, hL, fun q ⟨_, hq⟩ _ => ?_⟩
        change F (1, _) ∈ L
        rw [hF1]
        exact h (hVU hq)
    obtain ⟨V, hV, N, hN, hVM⟩ : ∃ V ∈ 𝓝 p, ∃ N : Set Y, IsCompact N ∧
        ∀ q ∈ V, ∀ h, (Φ (1, q)).snd h ∈ N := by
      by_cases hp : 2 / 3 < (p.wt : ℝ)
      · refine ⟨{q | 2 / 3 < (q.wt : ℝ)}, (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp,
          ∅, isCompact_empty, fun q hq h => ?_⟩
        change squash (1, q.wt) < 1 at h
        rw [squash_one_high hq] at h
        exact (lt_irrefl _ h).elim
      · have hp' : p.wt < 1 := show (p.wt : ℝ) < 1 by linarith
        obtain ⟨U, hU, L, hL, h⟩ := hgL (p.snd hp')
        obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
        refine ⟨_, (isOpen_snd hV).mem_nhds ⟨hp', hpV⟩, L, hL, fun q ⟨_, hq⟩ _ => ?_⟩
        change K (1, _) ∈ L
        rw [hK1]
        exact h (hVU hq)
    obtain ⟨D, hD, h⟩ := hfin L N hL hN
    exact ⟨U ∩ V, Filter.inter_mem hU hV, D, hD, fun q hq => h _ (hUL q hq.1) (hVM q hq.2)⟩
  have hΦW : Continuous fun q : I × W => (show W from Φ (q.1, q.2)) := by
    refine (S.join R O hS hR hM).continuous_prod_of_cellMap fun c => ?_
    obtain ⟨L, N, hL, hN, hc⟩ := S.exists_compact_coords R O hS hR hM c
    obtain ⟨D, hD, h⟩ := hfin (F '' univ ×ˢ L) (K '' univ ×ˢ N)
      ((isCompact_univ.prod hL).image F.continuous) ((isCompact_univ.prod hN).image K.continuous)
    have hcc := (S.join R O hS hR hM).continuous_cellMap c
    refine (S.join R O hS hR hM).continuous_of_finite (show Continuous fun q : I ×
      (T × CubeDisk _) => Φ (q.1, (S.join R O hS hR hM).cellMap c q.2) by fun_prop)
        fun _ => ⟨univ, Filter.univ_mem, D, hD, fun q _ => h _ (fun _ => ?_) fun _ => ?_⟩
    · exact ⟨_, ⟨trivial, (hc _ ⟨q.2, rfl⟩).1 _⟩, rfl⟩
    · exact ⟨_, ⟨trivial, (hc _ ⟨q.2, rfl⟩).2 _⟩, rfl⟩
  let i : GMap T W (PairJoin X Y) := ⟨(S.join R O hS hR hM).forget, fun _ _ => rfl⟩
  let j : GMap T (PairJoin X Y) W := ⟨⟨_, hj⟩, fun k p => hΦG k 1 p⟩
  have h₁ : IsGHomotopic T (ContinuousMap.id W) (j.1.comp i.1) :=
    ⟨⟨_, hΦW⟩, fun k t p => hΦG k t p, hΦ0, fun _ => rfl⟩
  have h₂ : IsGHomotopic T (ContinuousMap.id (PairJoin X Y)) (i.1.comp j.1) :=
    ⟨Φ, hΦG, hΦ0, fun _ => rfl⟩
  exact ⟨i, j, h₁.symm, h₂.symm⟩

end Compare

end TopComb.GCellSystem
