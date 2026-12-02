# 梁家聪研究稿 1.0 的本地存证材料

复现包为上一级目录的 `Liang-Torus-Cover-v1.0.zip`，SHA-256 为 `1c48d84caaee202b826a8dd613f9da6db99f7acd0217489eec947e07815e32da`。

`commitment.txt` 包含归档摘要和随机 32 字节盐值。`request.tsq` 是针对该文件生成的 RFC 3161 时间戳申请。它只含承诺摘要、所请求的算法、随机数等协议信息。申请中的摘要已经与本地原始字节核对。

本目录目前保存的是申请材料。外部时间戳只有在取得并核验时间戳机构签署的回执后才成立。该回执可证明摘要在签署时间已经存在。公开发表日期、提交账号的身份和学术认可分别依赖公开仓储记录、身份凭据和同行评价。

复核时，在项目根目录运行以下命令，并比对申请中的十六进制摘要。

```sh
openssl dgst -sha256 Liang-Torus-Cover-v1.0.zip
openssl dgst -sha256 priority/commitment.txt
openssl ts -query -in priority/request.tsq -text
```

取得第三方回执后，可用申请、回执和受信任的签发证书链执行 `openssl ts -verify`。须保留当前归档及承诺的原始字节。[RFC 3161](https://www.rfc-editor.org/rfc/rfc3161)
