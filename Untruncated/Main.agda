{-# OPTIONS --safe --cubical #-}
{-
  Main theorem:  S² ∨ S² is not an n-type, for any n.

  From `loopRetract` we get, for every k, a pointed retract

      Ω S^(2+k)  ⊴  Ω (S² ∨ S²)

  Applying Ω^(1+k) and set truncation turns the section into an
  injection π_(2+k)(S^(2+k)) → π_(2+k)(S² ∨ S²).  The left side
  contains two distinct elements (π_n(S^n) ≅ ℤ), but if S² ∨ S² were
  an n-type the right side would be a proposition for 2+k = 2+n.
  (overview.md §2.6, §3.6)
-}
module Untruncated.Main where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Relation.Nullary
open import Cubical.HITs.Sn
open import Cubical.HITs.Wedge
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn

open import Untruncated.Retract
open import Untruncated.WedgeTools
open import Untruncated.Induction

-- the space in question
W∙ : Pointed₀
W∙ = S₊∙ 2 ⋁∙ₗ S₊∙ 2

-- Ω S^(2+k) is a retract of Ω (S² ∨ S²)
sphereRetract : (k : ℕ) → Ω (S₊∙ (2 + k)) ⊴ Ω W∙
sphereRetract k =
  ⊴-trans (Ω⊴ (⊴⋁ᵣ {B = S₊∙ (2 + k)} {A = S₊∙ 2})) (loopRetract k)

-- iterated: Ω^(2+k) S^(2+k) is a retract of Ω^(2+k) (S² ∨ S²)
bigRetract : (k : ℕ) → (Ω^ (2 + k)) (S₊∙ (2 + k)) ⊴ (Ω^ (2 + k)) W∙
bigRetract k =
  subst2 _⊴_ (sym (flipΩPath (suc k))) (sym (flipΩPath (suc k)))
    (Ω^⊴ (suc k) (sphereRetract k))

-- the main theorem
notTruncated : (n : ℕ) → ¬ isOfHLevel n (S₊∙ 2 ⋁ S₊∙ 2)
notTruncated n h = znots (injPos 0≡1)
  where
  Sm : Pointed₀
  Sm = S₊∙ (2 + n)

  isoℤ : Iso (π (2 + n) Sm) ℤ
  isoℤ = fst (πₙSⁿ≅ℤ (suc n))

  el : ℤ → π (2 + n) Sm
  el = Iso.inv isoℤ

  hW : isOfHLevel ((2 + n) + 1) (S₊∙ 2 ⋁ S₊∙ 2)
  hW = subst (λ t → isOfHLevel (suc (suc t)) (S₊∙ 2 ⋁ S₊∙ 2))
             (+-comm 1 n)
             (isOfHLevelPlus 3 h)

  propΩ : isProp (typ ((Ω^ (2 + n)) W∙))
  propΩ = hLevΩ+ 1 (2 + n) hW

  propπ : isProp (π (2 + n) W∙)
  propπ = ST.elim2 (λ _ _ → isSetPathImplicit)
                   (λ a b → cong ∣_∣₂ (propΩ a b))

  ρ = bigRetract n

  secMap : π (2 + n) Sm → π (2 + n) W∙
  secMap = ST.map (fst (ρ .sec))

  retMap : π (2 + n) W∙ → π (2 + n) Sm
  retMap = ST.map (fst (ρ .ret))

  retr : (u : π (2 + n) Sm) → retMap (secMap u) ≡ u
  retr = ST.elim (λ _ → isSetPathImplicit)
                 (λ x → cong ∣_∣₂ (retPt ρ x))

  0≡1 : pos 0 ≡ pos 1
  0≡1 = isoInvInjective isoℤ (pos 0) (pos 1)
    ( sym (retr (el (pos 0)))
    ∙ cong retMap (propπ (secMap (el (pos 0))) (secMap (el (pos 1))))
    ∙ retr (el (pos 1)))
