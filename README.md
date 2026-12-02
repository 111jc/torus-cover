# 五个二元 de Bruijn 覆盖阵列与汉明行约束下的精确界

复现包 v1.0.0 已在 Zenodo 归档，版本 DOI 为 `10.5281/zenodo.24741946`。[Zenodo 归档](https://doi.org/10.5281/zenodo.24741946) · [GitHub Release](https://github.com/111jc/torus-cover/releases/tag/v1.0.0)

[中文阅读稿](paper/zh.pdf) · [英文阅读稿](paper/en.pdf) · [本次运行日志](review/run.log)

五个覆盖阵列的面积为 145、40、606、114、280。对最后一个实例，要求每个水平七位窗属于指定循环汉明码时，最小面积恰为 280。

## 复核结果与发表范围

对五个数组逐项重算最近距离分布并与 Lean 行数据比对。40 次删行测试及四组印刷十六进制行表也已核对。

五项面积对无约束问题都只给出上界。稿中对照的是已引文献的具体构造，宣传时应写清窗口、半径和行约束。 [原对照文献](https://arxiv.org/abs/2404.13674)

仓库引用条目沿用稿内姓名梁家聪（Jiacong Liang），版本状态为作者审阅稿。[引用条目](CITATION.cff)

## 代码、原稿与证据

[数组](source/arrays.json) · [矩形最优性证明](source/Formal/Rectangle.lean) · [数据与证明复算](source/reproduce.py)

`source/` 保存核验时所用的原版工程和原稿相对路径。`paper/` 给出本次整理的阅读稿，原稿版本或本地校订号为 1.0。[文件摘要](FILES.sha256)

## 复现

需要Lean 4.19.0、Lake、Python 3.10+。在整理总库根目录运行以下命令。脚本在临时目录中从源码构建，逐项核对 SHA-256 与原包清单，输出写到 `verification-run/`。

```sh
python research/verify.py torus-cover
```

单项导出包根目录的对应命令为 `python verify.py`。可用 `--lean-bin` 指定 Lean 与 Lake 的 bin 目录。[本项复核命令](checks.json)

## 引用与许可

作者为梁家聪（Jiacong Liang）。代码及 Lean 证明采用 MIT，论文和自制图表采用 CC BY 4.0，第三方材料沿用原许可。[引用信息](CITATION.cff) · [许可适用范围与全文](LICENSE)
