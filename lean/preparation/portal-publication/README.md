# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Eventual lower bound for the count of consecutive triples with small least common multiple

## Original statement

    For an infinite strictly increasing sequence $A=(a_i)_{i\ge 1}$ of positive integers, let $F(A,X,3)$ count the starting indices $i\ge 1$ for which $\operatorname{lcm}(a_i,a_{i+1},a_{i+2})<X$. Does there exist a sequence $A$ of this kind and a constant $c>0$ such that
    $$F(A,X,3)>cX^{1/3}\log X$$
    for all sufficiently large real $X$?

## Source or original work

    Paul Erdős, Some of my forgotten problems in number theory, Hardy-Ramanujan Journal 15 (1992), pp. 34–50. Printed page 48, the sentence after equation (3). The count is defined on printed pages 47–48.

## Definitions and assumptions

    The choices of $A$ and $c$ are fixed across all real $X\ge X_0$ for some real $X_0>1$. Here $\log$ denotes the natural logarithm.

## Source attribution

Authors: Paul Erdős

Location: Printed page 48, the sentence after equation (3). The count is defined on printed pages 47–48.

Erdős poses this question in his account of the joint work with Szemerédi. Erdős and Szemerédi give the infinitely-often lower bound in equation (3). Kenta Kitamura formalized a refutation covering every strictly increasing sequence of positive integers and every positive lower-bound coefficient.

Previous manuscript commit: `99e56399093eaeb3c460cf07889f7816c8b779a8`

## 中文题名

连续三项最小公倍数低于阈值的计数下界（埃尔德什问题 873 补问）

## 中文题面

设 $A=(a_i)_{i\ge 1}$ 是一个严格递增的无穷正整数序列。用 $F(A,X,3)$ 表示满足 $\operatorname{lcm}(a_i,a_{i+1},a_{i+2})<X$ 的起始下标 $i\ge 1$ 的个数。是否存在这样的序列 $A$ 和常数 $c>0$，使得对所有充分大的实数 $X$，都有
$$F(A,X,3)>cX^{1/3}\log X\,?$$

## 中文假设

序列 $A$ 和常数 $c$ 的选择对所有实数 $X\ge X_0$ 都相同，其中 $X_0>1$ 是某个实数阈值。$\log$ 表示自然对数。

## 中文来源说明

Paul Erdős，《Some of my forgotten problems in number theory》，《Hardy-Ramanujan Journal》第 15 卷（1992），第 34–50 页。印本第 48 页式（3）后的末句。计数函数定义见印本第 47–48 页。
