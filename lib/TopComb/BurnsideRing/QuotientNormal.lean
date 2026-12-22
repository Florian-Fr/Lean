module

public import TopComb.BurnsideRing.Basic

/-!
# Orbits of a normal subgroup: `A(G) → A(G/L)`

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (2.18), for a finite group `G`: for a
normal subgroup `L`, `X ↦ X/L` induces an additive map `A(G) → A(G/L)`.

* `OrbitsNormal L X`: the orbit set `X/L` of a `G`-set `X`, a `G/L`-set (`gL · Lx = L(gx)`).
* `OrbitsNormal.congr`: `G`-isomorphic `G`-sets have `G/L`-isomorphic orbit sets;
  `OrbitsNormal.sigmaEquiv`: `(⊔ X_i)/L ≅ ⊔ X_i/L`.
* `BurnsideRing.quotientNormalHom L : A(G) →+ A(G/L)` with
  `quotientNormalHom L [X] = [X/L]` (`quotientNormalHom_classOf`).
-/

@[expose] public section

noncomputable section

open MulAction

namespace TopComb

variable {G : Type*} [Group G] (L : Subgroup G) [L.Normal]

/-- The orbit set `X/L` of a `G`-set `X` under a normal subgroup `L`, a `G/L`-set. -/
def OrbitsNormal (X : Type*) [MulAction G X] : Type _ :=
  orbitRel.Quotient L X

namespace OrbitsNormal

variable {L} {X Y : Type*} [MulAction G X] [MulAction G Y]

/-- The orbit `Lx`. -/
def mk (x : X) : OrbitsNormal L X :=
  Quotient.mk (orbitRel L X) x

omit [L.Normal] in
lemma mk_surjective : Function.Surjective (mk : X → OrbitsNormal L X) :=
  Quotient.mk_surjective

omit [L.Normal] in
lemma mk_eq_mk {x y : X} : (mk x : OrbitsNormal L X) = mk y ↔ ∃ l : L, l • y = x :=
  Quotient.eq.trans (orbitRel_apply.trans mem_orbit_iff)

instance [Finite X] : Finite (OrbitsNormal L X) :=
  inferInstanceAs (Finite (Quotient (orbitRel L X)))

lemma smul_aux {g g' : G} (hg : g⁻¹ * g' ∈ L) {x x' : X} (hx : ∃ l : L, l • x' = x) :
    ∃ l : L, l • (g' • x') = g • x := by
  obtain ⟨l, rfl⟩ := hx
  set m := g⁻¹ * g'
  have hmem : g * ((l : G) * m⁻¹) * g⁻¹ ∈ L :=
    ‹L.Normal›.conj_mem _ (L.mul_mem l.2 (L.inv_mem hg)) g
  refine ⟨⟨_, hmem⟩, ?_⟩
  change (g * ((l : G) * m⁻¹) * g⁻¹) • g' • x' = g • (l : G) • x'
  rw [smul_smul, smul_smul]
  congr 1
  simp only [m]
  group

instance : SMul (G ⧸ L) (OrbitsNormal L X) where
  smul q y := Quotient.liftOn₂ q y (fun g x => (mk (g • x) : OrbitsNormal L X))
    fun _ _ _ _ hg hx => mk_eq_mk.mpr (smul_aux (QuotientGroup.leftRel_apply.mp hg)
      (mem_orbit_iff.mp (orbitRel_apply.mp hx)))

lemma smul_mk (g : G) (x : X) : ((g : G ⧸ L) • mk x : OrbitsNormal L X) = mk (g • x) := rfl

instance : MulAction (G ⧸ L) (OrbitsNormal L X) where
  one_smul y := by
    obtain ⟨x, rfl⟩ := mk_surjective y
    exact congrArg mk (one_smul G x)
  mul_smul q q' y := by
    obtain ⟨x, rfl⟩ := mk_surjective y
    induction q using QuotientGroup.induction_on with | H g => ?_
    induction q' using QuotientGroup.induction_on with | H g' => ?_
    exact congrArg mk (mul_smul g g' x)

/-- `G`-isomorphic `G`-sets have `G/L`-isomorphic orbit sets. -/
def congr (e : GSetEquiv G X Y) : GSetEquiv (G ⧸ L) (OrbitsNormal L X) (OrbitsNormal L Y) where
  toFun := Quotient.map e fun a b h => by
    obtain ⟨l, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨l, (e.map_smul (l : G) b).symm⟩)
  invFun := Quotient.map e.symm fun a b h => by
    obtain ⟨l, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨l, (e.symm.map_smul (l : G) b).symm⟩)
  left_inv y := by
    obtain ⟨x, rfl⟩ := mk_surjective y
    exact congrArg mk (e.toEquiv.symm_apply_apply x)
  right_inv y := by
    obtain ⟨x, rfl⟩ := mk_surjective y
    exact congrArg mk (e.toEquiv.apply_symm_apply x)
  map_smul' q y := by
    obtain ⟨x, rfl⟩ := mk_surjective y
    induction q using QuotientGroup.induction_on with | H g => ?_
    exact congrArg mk (e.map_smul g x)

/-- `(⊔_i X_i)/L ≅ ⊔_i X_i/L`. -/
def sigmaEquiv {ι : Type*} (X : ι → Type*) [∀ i, MulAction G (X i)] :
    GSetEquiv (G ⧸ L) (OrbitsNormal L (Σ i, X i)) (Σ i, OrbitsNormal L (X i)) where
  toFun := Quotient.lift (fun p => (⟨p.1, mk p.2⟩ : Σ i, OrbitsNormal L (X i))) fun a b h => by
    obtain ⟨l, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact congrArg (Sigma.mk b.1)
      (mk_eq_mk.mpr ⟨l, rfl⟩ : (mk ((l : G) • b.2) : OrbitsNormal L (X b.1)) = mk b.2)
  invFun p := Quotient.lift (fun x => (mk ⟨p.1, x⟩ : OrbitsNormal L (Σ i, X i)))
    (fun a b h => by
      obtain ⟨l, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
      exact (mk_eq_mk.mpr ⟨l, rfl⟩ :
        (mk (⟨p.1, (l : G) • b⟩ : Σ i, X i) : OrbitsNormal L (Σ i, X i)) = mk ⟨p.1, b⟩)) p.2
  left_inv y := by
    obtain ⟨x, rfl⟩ := mk_surjective y
    rfl
  right_inv := by
    rintro ⟨i, y⟩
    obtain ⟨x, rfl⟩ := mk_surjective y
    rfl
  map_smul' q y := by
    obtain ⟨x, rfl⟩ := mk_surjective y
    induction q using QuotientGroup.induction_on with | H g => ?_
    rfl

end OrbitsNormal

namespace BurnsideRing

variable [Finite G]

/-- **tom Dieck IV (2.18)** for finite `G`: the additive map `A(G) → A(G/L)` induced by
`X ↦ X/L`. -/
def quotientNormalHom : BurnsideRing G →+ BurnsideRing (G ⧸ L) :=
  lift fun o => classOf (OrbitsNormal L (G ⧸ o.out))

variable {L}

/-- `[X] ↦ [X/L]`. -/
theorem quotientNormalHom_classOf (X : Type*) [MulAction G X] [Finite X] :
    quotientNormalHom L (classOf X) = classOf (OrbitsNormal L X) := by
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  have hq : ∀ K : Subgroup G,
      quotientNormalHom L (classOf (G ⧸ K)) = classOf (OrbitsNormal L (G ⧸ K)) := fun K => by
    rw [classOf_quotient, quotientNormalHom, lift_orbitClass]
    exact classOf_congr (OrbitsNormal.congr (quotientEquivOfIsConjugate
      (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk K)))))
  rw [← classOf_congr (orbitDecomposition G X), classOf_sigma, map_sum,
    Finset.sum_congr rfl fun ω _ => hq (stabilizer G ω.out), ← classOf_sigma,
    classOf_congr (OrbitsNormal.congr (L := L) (orbitDecomposition G X)).symm,
    classOf_congr (OrbitsNormal.sigmaEquiv (L := L) _)]

end BurnsideRing

end TopComb
