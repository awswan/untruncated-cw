{-# OPTIONS --safe --cubical #-}
{-
  The induction (proof.md "Claim"):

      Ω (S² ∨ S^(2+k))  ⊴  Ω (S² ∨ S²)      for every k.

  Base case: reflexivity.  Step: the Engine at X := S^(1+k) (so that
  ΣX = S^(2+k) and ΣΣX = S^(3+k) definitionally), composed with wedge
  symmetry and the inductive hypothesis.
-}
module Untruncated.Induction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.HITs.Sn
open import Cubical.HITs.Wedge
open import Cubical.Homotopy.Loopspace

open import Untruncated.Retract
open import Untruncated.WedgeTools
open import Untruncated.Engine

loopRetract : (k : ℕ)
            → Ω (S₊∙ 2 ⋁∙ₗ S₊∙ (2 + k)) ⊴ Ω (S₊∙ 2 ⋁∙ₗ S₊∙ 2)
loopRetract zero = ⊴-refl
loopRetract (suc k) =
  ⊴-trans
    (⊴∘≃∙ (engine (S₊∙ (suc k))) (Ω≃∙ ⋁comm∙))
    (loopRetract k)
