import SphericalRips.RipsAttachLemma
import SphericalRips.RipsAttachCollar
import SphericalRips.RipsAttachSpace
import TopComb.Homotopy.CofibrationGluing

/-!
# The law space at a rigid critical level is homotopy equivalent to `Q ∪_f D`

Manuscript, proof of Theorem `thm:second`: "the map `R⁰` on `B⁰_N(r*_n)` together with the
identities of `S_*` and `D_*` defines a map of pushouts `B⁰_N(r*_n) ∪_{S_*} D_* → Q_d ∪_f D_* = Y_d`
on the nose. The map `R⁰` is a homotopy equivalence …, and the inclusion `S_* ↪ D_*` is a
cofibration, so this map of pushouts is a homotopy equivalence by the gluing lemma."

In the non-merging law spaces `B'_N` the attached piece is the split-weight bundle `D_N`, so the
map of pushouts is

* on `D_N`: `merge : D_N → D = SO(m) ×_{G⁺_X} P(X)` (a homotopy equivalence of pairs,
  `dEquiv`, `sEquiv`);
* on `B'^C_N`: a homotopy equivalence `R : B'^C_N ≃ₕ Q` compatible with the attaching map
  `f : S → Q` (`R ∘ lawC = f ∘ merge` on `S_N`).

`attachMap` is the induced map `B'_N(t) → Q ∪_f D` (`attachMap_lawD`, `attachMap_forgetC`), and
`exists_homotopyEquiv_attach` shows it is a homotopy equivalence, by
`TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout` with the cofibrations `S_N ⊂ D_N`
(`hasHomotopyExtensionProperty_SN`) and `S ⊂ D` (`hasHomotopyExtensionProperty_sStar`).
-/

noncomputable section

open CategoryTheory Topology

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}
  {C : Finset (Eu m) → Prop}
  (hα : BandParam m α) (D : AttData m α X) (hc : AttCond C X α) (hadm : CAdm m N α C)
  (hCh : Hereditary C) {Q : Type} [TopologicalSpace Q] (R : C(BLaw m N α C, Q))
  (f : C(SStar D.inj, Q)) (hRf : ∀ a : SN D N, R (lawC hα D hc hadm a) = f (mergeS D a))

include hRf in
theorem attach_compat (a : SN D N) :
    attDk (SStar D.inj) f (merge D a.1) = attIn (SStar D.inj) f (R (lawC hα D hc hadm a)) := by
  rw [hRf a]
  exact attDk_of_mem (SStar D.inj) f a.2

/-- **The map `B'_N(t) → Q ∪_f D`** induced by `merge` on `D_N` and `R` on `B'^C_N`. -/
def attachMap : C(TLaw m N α, AttSp (SStar D.inj) f) :=
  ((isPushout_attach hα D hc hadm hCh).desc
    (TopCat.ofHom ((attDk (SStar D.inj) f).comp (merge D)))
    (TopCat.ofHom ((attIn (SStar D.inj) f).comp R))
    (by ext a; exact attach_compat hα D hc hadm R f hRf a)).hom

theorem attachMap_lawD (d : DN X N α) :
    attachMap hα D hc hadm hCh R f hRf (lawD X N α d) = attDk (SStar D.inj) f (merge D d) :=
  ConcreteCategory.congr_hom ((isPushout_attach hα D hc hadm hCh).inl_desc _ _ _) d

theorem attachMap_forgetC (z : BLaw m N α C) :
    attachMap hα D hc hadm hCh R f hRf (forgetC z) = attIn (SStar D.inj) f (R z) :=
  ConcreteCategory.congr_hom ((isPushout_attach hα D hc hadm hCh).inr_desc _ _ _) z

/-- **The law space at a rigid critical level is homotopy equivalent to `Q ∪_f D`**: if
`R : B'^C_N → Q` is a homotopy equivalence compatible with the attaching map, the induced map
`B'_N(t) → Q ∪_f (SO(m) ×_{G⁺_X} P(X))` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_attach (hN : Fintype.card ι ≤ N)
    (eR : ContinuousMap.HomotopyEquiv (BLaw m N α C) Q)
    (heR : eR.toFun = R) :
    ∃ e : ContinuousMap.HomotopyEquiv (TLaw m N α) (AttSp (SStar D.inj) f),
      e.toFun = attachMap hα D hc hadm hCh R f hRf := by
  refine TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout
    (isPushout_attach hα D hc hadm hCh) (isPushout_attSp (SStar D.inj) f)
    IsEmbedding.subtypeVal ?_ IsEmbedding.subtypeVal ?_
    (sEquiv D hN) (dEquiv D hN) eR (attachMap hα D hc hadm hCh R f hRf)
    (fun a => rfl) (fun a => ?_) (fun d => attachMap_lawD hα D hc hadm hCh R f hRf d)
    (fun z => ?_)
  · change TauCeti.HasHomotopyExtensionProperty (Set.range (Subtype.val : SN D N → DN X N α))
    rw [Subtype.range_coe]
    exact hasHomotopyExtensionProperty_SN D
  · change TauCeti.HasHomotopyExtensionProperty
      (Set.range (Subtype.val : SStar D.inj → DStar D.inj))
    rw [Subtype.range_coe]
    exact hasHomotopyExtensionProperty_sStar D.inj D.intPt
  · change eR (lawC hα D hc hadm a) = f (sEquiv D hN a)
    rw [show (eR : BLaw m N α C → Q) = R from congrArg DFunLike.coe heR, hRf a]
    rfl
  · change attachMap hα D hc hadm hCh R f hRf (forgetC z) = attIn (SStar D.inj) f (eR z)
    rw [attachMap_forgetC, show (eR : BLaw m N α C → Q) = R from congrArg DFunLike.coe heR]

end SphericalRips.Attach
